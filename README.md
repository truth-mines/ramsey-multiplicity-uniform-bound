# Uniform Upper Bound `c_t < 0.76962364 · 2^(1 - choose(t, 2))` for the Ramsey Multiplicity of Cliques (`t ≥ 6`)

Standalone Lean 4.35.0 formalization over Mathlib proving unconditionally that the two-colour
Ramsey multiplicity constant `c_t = multiplicity t` of the complete graph `K_t` satisfies

$$
c_t < 0.76962364 \cdot \frac{2}{2^{\binom{t}{2}}} \qquad (t \ge 6),
$$

together with the full-space bound `c_t < 0.776365 · (2 / 2 ^ choose(t, 2))` for all `t ≥ 6`, the
large-clique bound `c_t < 0.760438372 · (2 / 2 ^ choose(t, 2))` for all `t ≥ 64`, limit existence
(`minDensity t N → multiplicity t` as `N → ∞`), exact characterization of the `t = 12` peak for
both rational construction sequences, an infinite family of quantitative gains for `t ≥ 10` with
`t % 8 ∈ {2, 3, 4}`, and definition-fidelity certifications.

## Mathematical Context

For an integer `t ≥ 2`, let `c_t` be the limit as `N → ∞` of the minimum proportion of
monochromatic `t`-element subsets over all red/blue edge-colourings of `K_N`. The independent
fair-colouring benchmark is `p_t = 2 / 2 ^ choose(t, 2) = 2 ^ (1 - choose(t, 2))`.

- **Triangles and Erdős's question**: A. W. Goodman (*The American Mathematical Monthly* 66(9),
  1959, 778–783, `doi:10.1080/00029890.1959.11989408`) determined `c_3 = 1 / 4 = p_3`. P. Erdős
  (1962) conjectured `c_t = p_t` for all `t ≥ 3`.
- **Disproof and general upper bounds**: A. Thomason (*Journal of the London Mathematical Society*
  s2-39(2), 1989, 246–255, `doi:10.1112/jlms/s2-39.2.246`) disproved Erdős's conjecture for all
  `t ≥ 4` via finite-field quadratic-form colourings (giving `c_4 < 1 / 33`). C. Jagger,
  P. Šťovíček, and A. Thomason (*Combinatorica* 16(1), 1996, 123–141, `doi:10.1007/BF01300130`)
  developed general subgraph multiplicity bounds; the resulting general factor `0.835 · p_t` is
  cited by O. Parczyk, S. Pokutta, C. Spiegel, and T. Szabó (*Foundations of Computational
  Mathematics* 25(5), 2025, 1777–1814, `doi:10.1007/s10208-024-09675-6`) for `t ≥ 7` and by
  C. Even-Zohar and N. Feinstein (*Improved Constructions for Ramsey Multiplicities*,
  `arXiv:2612.16697`, Section 2.1) for `t ≥ 6`. C. Even-Zohar and N. Linial (*Graphs and
  Combinatorics* 31(5), 2015, 1367–1380, `doi:10.1007/s00373-014-1475-4`, `arXiv:1312.1205`,
  Section 4) formulated the quadratic tensor family `K_4 ⊗ M_4^(⊗ k)` and its `t = 6` instance.
- **Individual small cliques**: Sharper upper bounds are known for fixed small cliques, including
  `K_4`, `K_5`, and `K_6` (see Parczyk–Pokutta–Spiegel–Szabó 2025, Even-Zohar–Feinstein 2026, and
  Palomar entries `PALOMAR-2026-12-13-000038` for `K_5` and `PALOMAR-2026-12-12-000072` /
  `PALOMAR-2026-12-02-000004` for `K_6`).
- **Scope boundary**: This formalization proves **uniform** upper bounds valid for all `t ≥ 6`
  (`c_t < 0.76962364 · p_t` and `c_t < 0.776365 · p_t`) and all `t ≥ 64` (`c_t < 0.760438372 · p_t`).
  Stronger individual estimates remain applicable for specific small cliques, and determining exact
  values of `c_t` for `t ≥ 4` (as well as whether `c_t / p_t → 0` as `t → ∞`, asked by Rödl)
  remains open and outside the scope of this repository.

## Main Verified Theorems (`Challenge.lean`)

All 18 declarations below are stated in [`Challenge.lean`](Challenge.lean) using only proof-free
local definitions built over Mathlib primitives and proved in [`Solution.lean`](Solution.lean)
(via `RamseyMultiplicity`) with zero `sorry`, zero `native_decide`, and only the three standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The first 10 declarations—including all
three headline upper bounds—use only the six standard combinatorial definitions (`Monochromatic`,
`monoCount`, `Colouring`, `minimum`, `minDensity`, `multiplicity`).

| Declaration | Statement |
| :--- | :--- |
| `RamseyMultiplicity.monoCount_const` | `∀ N t b, monoCount (fun _ _ : Fin N => b) t = N.choose t` |
| `RamseyMultiplicity.minimum_three_five` | `minimum 3 5 = 0` (witnessing `R(3, 3) > 5`) |
| `RamseyMultiplicity.multiplicity_two` | `multiplicity 2 = 1` (exact normalization on `K_2`) |
| `RamseyMultiplicity.minimum_attained` | `∀ t N, ∃ E : Colouring N, monoCount E.val t = minimum t N` |
| `RamseyMultiplicity.minDensity_mono` | `∀ t, Monotone (minDensity t)` |
| `RamseyMultiplicity.minDensity_le_one` | `∀ t N, minDensity t N ≤ 1` |
| `RamseyMultiplicity.tendsto_minDensity` | `∀ t, Tendsto (minDensity t) atTop (𝓝 (multiplicity t))` |
| `RamseyMultiplicity.multiplicity_uniform_neighbourhood` | `∀ t, 6 ≤ t → multiplicity t < 76962364 / 100000000 * (2 / 2 ^ (t.choose 2))` |
| `RamseyMultiplicity.multiplicity_uniform` | `∀ t, 6 ≤ t → multiplicity t < 776365 / 1000000 * (2 / 2 ^ (t.choose 2))` |
| `RamseyMultiplicity.multiplicity_large` | `∀ t, 64 ≤ t → multiplicity t < 760438372 / 1000000000 * (2 / 2 ^ (t.choose 2))` |
| `RamseyMultiplicity.multiplicity_le_ratio` | `∀ n, 1 ≤ n → multiplicity (n + 1) ≤ (ratio n : ℝ) * (2 / 2 ^ ((n + 1).choose 2))` |
| `RamseyMultiplicity.multiplicity_le_neighbourhood` | `∀ t k, 2 ≤ t → 2 ≤ k → multiplicity t ≤ (neighbourhoodRatio t k : ℝ) * (2 / 2 ^ (t.choose 2))` |
| `RamseyMultiplicity.multiplicity_le_combined` | `∀ t, 2 ≤ t → multiplicity t ≤ (combinedRatio t : ℝ) * (2 / 2 ^ (t.choose 2))` |
| `RamseyMultiplicity.ratio_le_peak` | `∀ n, 5 ≤ n → ratio n ≤ ratio 11` |
| `RamseyMultiplicity.ratio_peak` | `ratio 11 = 1922185718573554914036055405 / 2475880078570760549798248448` |
| `RamseyMultiplicity.combined_peak` | `combinedRatio 12 = neighbourhoodRatio 12 12 ∧ 769 / 1000 < combinedRatio 12 ∧ combinedRatio 12 < 76962364 / 100000000` |
| `RamseyMultiplicity.combined_lt_peak` | `∀ t, 6 ≤ t → t ≠ 12 → combinedRatio t < combinedRatio 12` |
| `RamseyMultiplicity.neighbourhood_gain` | `∀ t, 10 ≤ t → 2 ≤ t % 8 ∧ t % 8 ≤ 4 → neighbourhoodRatio t t + d (t / 2) / 3 < ratio (t - 1)` |

Companion modules in `RamseyMultiplicity/` (`OptimalBias`, `QuadraticLower`, `QuadraticOptimum`,
`QuadraticBlowup`, `QuadraticLimit`, `QuadraticRigidity`, `QuadraticSeparation`) also formalize
sharp optimality, balanced blow-up limits, asymptotic limit enclosures, rigidity for `t ≥ 64`, and
separation theorems within the whole-space binary quadratic family; these companion theorems are
compiled in `Solution.lean` but are outside the 18 declarations compared by `comparator.json`.

## Module and Declaration Index

| Module | Verified Public Definitions and Declarations |
| :--- | :--- |
| `Challenge.lean` | Proof-free public interface (`Monochromatic`, `monoCount`, `Colouring`, `minimum`, `minDensity`, `multiplicity`, `d`, `red`, `pairs`, `blue`, `ratio`, `puncturedRed`, `neighbourhoodMass`, `neighbourhoodRatio`, `combinedRatio`) and all 18 compared theorem declarations |
| `RamseyMultiplicity/ChallengeDefs.lean` | Byte-identical mirror of `Challenge.lean`'s imports and 15 public definitions |
| `RamseyMultiplicity/Quadratic.lean` | `Quadratic`, `Law`, `Quadratic.rad`, `Quadratic.coeff`, `Quadratic.cut`, `Law.signed_radical_mass`, `Law.radical_mass`, `Law.cut_law`, `Law.pair_law` |
| `RamseyMultiplicity/Recursions.lean` | `marked`, `link`, `count`, `count_scale`, `count_translate`, `Law.red_count`, `Law.pair_mass`, `Law.blue_count`, `Law.root_count` |
| `RamseyMultiplicity/RedBound.lean` | `small_ratio`, `red_base`, `red_middle`, `d_succ`, `d_pos`, `d_mono`, `d_cancel`, `red_unit`, `red_tail` |
| `RamseyMultiplicity/BlueBound.lean` | `cost`, `blue_product`, `cost_d`, `ratio_strict`, `ratio_le_peak`, `ratio_peak`, `ratio_uniform`, `ratio_large` |
| `RamseyMultiplicity/Planes.lean` | `uniform`, `Plane`, `plane`, `plane_law`, `Quadratic.prod`, `Law.prod`, `exists_quad` |
| `RamseyMultiplicity/Sampling.lean` | `indicator`, `Hit`, `colour`, `count_sum`, `uniform_sum`, `sampling_identity`, `exists_colouring` |
| `RamseyMultiplicity/Limit.lean` | `minimum_le`, `minimum_attained`, `minimum_le_choose`, `delete`, `deletion_bound`, `minimum_step`, `minDensity_mono`, `minDensity_le_one`, `tendsto_minDensity`, `monoCount_const`, `minimum_three_five`, `multiplicity_two` |
| `RamseyMultiplicity/Main.lean` | `ratio_colouring`, `multiplicity_le_ratio`, `multiplicity_uniform`, `multiplicity_large` |
| `RamseyMultiplicity/WeightedSampling.lean` | `restriction_mass`, `weighted_restriction`, `weighted_sample`, `multiplicity_le_weighted` |
| `RamseyMultiplicity/Punctured.lean` | `punctured`, `Law.punctured_mass`, `Law.punctured_red`, `punctured_blue_eq` |
| `RamseyMultiplicity/NeighbourhoodBound.lean` | `neighbourhoodMass_pos`, `multiplicity_le_neighbourhood`, `multiplicity_le_combined`, `combined_peak`, `peak_comparisons`, `fullSpace_except_peak`, `combined_lt_peak`, `multiplicity_uniform_neighbourhood` |
| `RamseyMultiplicity/BlueCycle.lean` | `cycleFactor`, `blue_cycle`, `blue_cycle_step`, `blue_cycle_bound` |
| `RamseyMultiplicity/NeighbourhoodGain.lean` | `puncturedRed_le`, `neighbourhood_eq`, `neighbourhood_compare`, `neighbourhoodMass_pow`, `neighbourhood_gain` |
| `RamseyMultiplicity/OptimalBias.lean` | Companion module: `ellipticSum`, `bestExponent`, `blue_lower`, `elliptic_min` |
| `RamseyMultiplicity/QuadraticLower.lean` | Companion module: `radicalMass`, `negative_dyadic`, `positive_lower`, `balanced_blue`, `nonnegative_bias` |
| `RamseyMultiplicity/QuadraticOptimum.lean` | Companion module: `bias`, `quadraticRatio`, `optimum`, `quadratic_equality_iff`, `quadratic_minimum`, `quadratic_uniform_optimum`, `quadratic_large_obstruction` |
| `RamseyMultiplicity/QuadraticBlowup.lean` | Companion module: `tupleScore`, `blowupRatio`, `distinctProb`, `collision_bound`, `blowup_tendsto`, `blowupLimits`, `blowup_minimum` |
| `RamseyMultiplicity/QuadraticLimit.lean` | Companion module: `redEnvelope`, `optimum_tendsto`, `limit_enclosure`, `quadraticLimit_bounds` |
| `RamseyMultiplicity/QuadraticRigidity.lean` | Companion module: `red_off_diagonal`, `quadratic_gap`, `quadratic_isolation`, `near_optimal_size`, `least_alphabet` |
| `RamseyMultiplicity/QuadraticSeparation.lean` | Companion module: `puncturedRed_loss`, `neighbourhood_above_optimum`, `neighbourhood_below_optimum`, `neighbourhood_improves_iff`, `multiplicity_below_blowups` |
| `RamseyMultiplicity.lean` | Root library re-exporting all 21 submodules in `RamseyMultiplicity/` |
| `Solution.lean` | Thin top-level entry point re-exporting `RamseyMultiplicity` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Adapted Sources

- **A. Thomason**, *A Disproof of a Conjecture of Erdős in Ramsey Theory*, Journal of the London
  Mathematical Society **s2-39**(2) (1989), 246–255, `doi:10.1112/jlms/s2-39.2.246`. Introduced
  binary quadratic-form edge colourings to disprove Erdős's Ramsey multiplicity conjecture for all
  `t ≥ 4`.
- **C. Jagger, P. Šťovíček, and A. Thomason**, *Multiplicities of subgraphs*, Combinatorica
  **16**(1) (1996), 123–141, `doi:10.1007/BF01300130`. Established general subgraph multiplicity
  upper bounds (including the general factor `0.835` for cliques).
- **C. Even-Zohar and N. Linial**, *A Note on the Inducibility of 4-Vertex Graphs*, Graphs and
  Combinatorics **31**(5) (2015), 1367–1380, `doi:10.1007/s00373-014-1475-4` (`arXiv:1312.1205`,
  Section 4). Formulated the binary quadratic tensor family `K_4 ⊗ M_4^(⊗ k)` and its `t = 6`
  instance.

### Background Literature

- **A. W. Goodman**, *On Sets of Acquaintances and Strangers at any Party*, The American
  Mathematical Monthly **66**(9) (1959), 778–783, `doi:10.1080/00029890.1959.11989408`.
- **O. Parczyk, S. Pokutta, C. Spiegel, and T. Szabó**, *New Ramsey Multiplicity Bounds and Search
  Heuristics*, Foundations of Computational Mathematics **25**(5) (2025), 1777–1814,
  `doi:10.1007/s10208-024-09675-6`.
- **C. Even-Zohar and N. Feinstein**, *Improved Constructions for Ramsey Multiplicities*,
  `arXiv:2612.16697` (2026).

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata.

## License

MIT — see [`LICENSE`](LICENSE).
