# Proof of the reduction of non-split gamma factors to three premises

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitSimpleAlgebraGammaReductionProof`,
namespace `Langlands.GodementJacquet.SimpleAlgebra.Reduction`. The theorem
`nonsplitSimpleAlgebraGammaReduction` proves `NonsplitSimpleAlgebraGammaReductionStatement`.
It derives `Langlands.Automorphic.DivisionHeckeClass.NonsplitSimpleAlgebraGammaExistsStatement`
from the zeta data of absolutely cuspidal representations of non-split algebras
(`NonsplitAbsolutelyCuspidalZetaDataStatement`), the passage of zeta data to induced
representations (`IdempotentInductionZetaDataStatement`), and the embedding of representations
with a nonzero Jacquet module into induced representations
(`IdempotentParabolicSubrepresentationStatement`).

The proof adapts the Godement–Jacquet reduction to absolutely cuspidal representations
(1972, §3). It iterates the maximal-parabolic steps by strong induction on the degree. The
page of `NonsplitSimpleAlgebraGammaReductionStatement` compares this induction with the
argument on printed pp. 46–47.

## Auxiliary results

* `finrank_corner_lt` shows that `dim_K (e A e) < dim_K A` for a finite-dimensional
  `K`-algebra `A` and an idempotent `e ≠ 1`. The inclusion `e A e → A`
  (`Langlands.Brauer.cornerInclusion`) is injective. If the dimensions were equal it would be
  surjective, and a preimage of `1` gives `1 = e · 1 = e`.
* `exists_corner_degree` applies to a simple `K`-algebra `A` of finite dimension `n²` with no
  `K`-algebra isomorphism to `M_n(K)`, and a nontrivial idempotent `e`. It shows that `e A e`
  has dimension `n'²` with `n' < n` and has no `K`-algebra isomorphism to `M_{n'}(K)`.
  The proof uses `Langlands.Brauer.exists_matrix_divisionRing_corner` to obtain a division
  algebra `D` and isomorphisms `A ≅ M_N(D)`, `e A e ≅ M_m(D)` with `N, m ≥ 1`.
  The diagonal embedding into `M_N(D)` makes `D` finite-dimensional. For `d = dim_K D`
  the equality `n² = N² d` gives `N ∣ n`, `n = N k` and `d = k²` with `k ≥ 1`.
  Then `dim_K (e A e) = m² k² = (m k)²`, and `m k < N k = n` by
  `finrank_corner_lt`. If `e A e ≅ M_{mk}(K)`, then `M_m(D) ≅ M_{mk}(K)` and the uniqueness of
  the division algebra (`Langlands.Brauer.nonempty_algEquiv_of_matrix_division`) gives
  `D ≅ K`, so `d = 1`, `k = 1`, and `A ≅ M_N(D) ≅ M_N(K) = M_n(K)`, a contradiction.
* `exists_eq_smul_one_of_central` proves that an element `z` commuting with the whole group
  acts by a scalar on an irreducible admissible representation `σ`. It applies
  `admissibleSchur_scalarEndomorphism` (module `Langlands.Representation.Smooth.Schur.Proof`)
  to the self-intertwining operator `σ(z)`.
* `biSmoothMatrixCoefficients_le_of_injective` applies to an injective intertwining map `T : π → ρ`
  between smooth representations of a topological group in which compact open subgroups are
  cofinal among open subgroups. The smooth dual of `ρ` surjects onto that of `π` along `T`
  (`contragredientMap_surjective_of_injective_of_compact_cofinal`, module
  `Langlands.Representation.Smooth.Contragredient.ExactProof`). For a smooth `ℓ` this gives
  `ℓ = m ∘ T` with `m` smooth, so `ℓ(π(g) v) = m(ρ(g) T v)` and the coefficients of `π`
  belong to the coefficient span of `ρ`.
* `simpleCoefficients_subset` carries the inclusion of coefficient spans to the sets of
  zero extensions. `HasSimpleZetaData.mono` restricts the data of `ρ` to the smaller set
  with the same `γ` and Haar measure.
* `isSimpleGammaFactor_of_forall_exists` uses the pair of convergent rational continuations
  `R₀`, `R₀'` supplied for each test function and coefficient. Any pair `R`, `R'` in the
  hypotheses of `IsSimpleGammaFactor` equals `R₀`, `R₀'` by `HasRationalContinuation.unique`
  (module `Langlands.Representation.RankinSelberg.RationalContinuation`) when `1 < q`.
* `exists_isCompact_openSubgroup_le` gives a compact open subgroup inside any open subgroup
  of `Bˣ` for a finite-dimensional algebra `B` over a nonarchimedean local field `F` with its module
  topology. Since `B` is homeomorphic to a finite power of `F`, it is Hausdorff, locally compact
  and totally disconnected. The unit group is open in `B` (`finiteAlgebra_isOpenEmbedding_unitsVal`),
  so van Dantzig's theorem (`LocallyProfiniteProof.vanDantzig`) applies.

## The induction

For fixed `p`, `F` and `TF`, `zetaData_of_premises` proves by strong induction on `n` that for
every non-split central simple `B` of dimension `n²` (module topology, Borel σ-algebra), every
nontrivial unitary additive character `ψ` and every irreducible admissible `π` of `Bˣ`, the
predicate `HasSimpleZetaData q |·| n ψ π` holds.

* If `IsAbsolutelyCuspidal F π`, the first premise applies.
* Otherwise there is an idempotent `e ≠ 0, 1` with
  `Jacquet.Localization.relations π U_e 1 ≠ ⊤`, where `U_e = 1 + e B (1 − e)`.
  The third premise gives irreducible admissible representations `σ'`, `σ''`
  of `(e B e)ˣ` and `((1 − e) B (1 − e))ˣ` and an injective intertwining map
  `T : π → idempotentInduced F he σ' σ''`.
* `exists_corner_degree` for `e` and for `1 − e` gives degrees `n', n'' < n` for which both
  corners are non-split. `Langlands.Brauer.isCentral_corner` and
  `Langlands.Brauer.isSimpleRing_corner` show that they are central simple. The induction
  hypothesis gives zeta data for `σ'` (with `n'`) and `σ''` (with `n''`).
* The scalars `a ∈ Fˣ` are central in the corner unit groups, so they act by scalars on `σ'` and
  `σ''` (`exists_eq_smul_one_of_central`). The second premise gives zeta data for the induced
  representation with `n`.
* The induced representation is smooth (`Induction.smoothInduced_smooth`) and `π` is smooth
  by admissibility. Applying `biSmoothMatrixCoefficients_le_of_injective` with
  `exists_isCompact_openSubgroup_le` puts the coefficients of `π` among those of the induced
  representation. `HasSimpleZetaData.mono` gives zeta data for `π`.

## The theorem

`nonsplitSimpleAlgebraGammaReduction` takes the three premises and the data of
`NonsplitSimpleAlgebraGammaExistsStatement`, obtains `γ ≠ 0`, a Haar measure and the
functional equations for some continuations from `zetaData_of_premises`, and concludes with
`isSimpleGammaFactor_of_forall_exists`, using `1 < q`
(`Langlands.PadicField.TopologicalData.residueCardinality_gt_one`).

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Proposition 2.12, printed pp. 25–26. Theorem 3.3, printed pp. 30–31. Theorem 3.4,
  printed p. 36. Proposition 3.5, Corollary 3.6 and the end of the reduction to absolutely
  cuspidal representations, printed pp. 46–47.
