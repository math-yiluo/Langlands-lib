# Closures of compact-stable subspaces of the constituent

Module `Langlands.Shimura.Unitary.HarrisUnitaryConstituentClosure` (namespace
`Langlands.Shimura`) proves two analytic facts about the compact-finite constituent of an
irreducible summand of `L²(Δ \ G¹)`: the orthogonal projection onto the closure of a
compact-stable subspace maps the constituent back into that subspace, and, if the constituent is
dense, smooth functions in the summand are approximated by elements of the constituent in the
graph norm of the real derivatives. Both arguments use the symmetric sum of squares
`D = ∑_k Y_k²`. Closure recovery uses the finite-dimensionality of the kernels of polynomials
in `D` on the compact quotient. Graph-norm approximation uses finite-dimensional compact-stable
subspaces of the constituent, their stability under `D`, the symmetry of `D` and the energy
identity `Re ⟪ι (D f), ι f⟫ = -∑_k ‖ι (D_{Y_k} f)‖²`.

## Setting

The notation is that of `HarrisUnitaryConstituentAdmissible`: `0 < n`, `Q = Δ \ G¹` compact,
`S∞ = harrisUnitarySmoothQuotient n I d Δ`, `R∞` right translation by
`K = harrisUnitaryCompact n I d`, `π` a Lie action differentiating right translation,
`L` a square-integrable realization with embedding `ι = L.smoothEmbedding`, and `H` a nonzero
closed invariant subspace of `Lp ℂ 2 L.measure` whose only closed invariant subspaces are `0` and
`H`. `V = harrisUnitaryConstituent L H`.

- `harrisUnitarySquareFamilyFin n I d` is the real spanning family `harrisUnitarySquareFamily`
  of `HarrisUnitaryCasimir`, reindexed by `Fin m` through `Fintype.equivFin`; write `Y_k` for
  its members.
- `D = harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamilyFin n I d) = ∑_k D_{Y_k}²`,
  where `D_Y = harrisUnitaryRealRightAction Δ Y`.

## Abstract lemmas

For a complex vector space `E`, a complex inner product space `F` and a linear map
`ι : E → F`, an operator `A` on `E` is *symmetric* when `⟪ι (A f), ι g⟫ = ⟪ι f, ι (A g)⟫` for all
`f, g`.

- `exists_eq_add_of_symmetric`: if `ι` is injective, `A` symmetric and `U` a
  finite-dimensional `A`-stable subspace, every `m ∈ U` is `a + A u` with `a, u ∈ U` and
  `A a = 0`. On `U`, `ker A ∩ A(U) = 0`: if `a = A u` and `A a = 0` then
  `⟪ι a, ι a⟫ = ⟪ι u, ι (A a)⟫ = 0`. By rank–nullity `ker A + A(U) = U`.
- `starProjection_map_ker_mem`: let `A` be symmetric, `ι` injective, `M ≤ S` subspaces such that
  every element of `M` lies in a finite-dimensional `A`-stable subspace of `M`, and
  `N = ker A ∩ S`. Then the orthogonal projection onto `ι(N)` maps `ι(M)` into `ι(M ∩ N)`:
  writing `m = a + A u` as above, `a ∈ M ∩ N` is fixed, and `ι (A u)` is orthogonal to `ι(N)`
  because `⟪ι n, ι (A u)⟫ = ⟪ι (A n), ι u⟫ = 0`.
- `starProjection_closure_mem_of_kernel`: if `ι(M ∩ N)` is finite-dimensional and the projection
  `Q` onto `ι(N)` maps `ι(M)` into `ι(M ∩ N)`, then the projection `P` onto the closure `W` of
  `ι(M)` maps `ι(N)` into `ι(M)`. Indeed `Q` preserves `W` (continuity of `Q`), so `Q` and `P`
  commute (`Q` is self-adjoint); for `y ∈ N`, `P ι y = P Q ι y = Q P ι y`, which lies in `Q(W)`,
  contained in the closure of `ι(M ∩ N)`, which is closed because it is finite-dimensional.
- `exists_starProjection_map_symmetric`: for `A` symmetric and `U` an `A`-stable subspace whose
  image has an orthogonal projection `Q`, and any `z`, there is `w ∈ U` with `ι w = Q (ι z)` and
  `Q (ι (A z)) = ι (A w)`: `ι (A z) - ι (A w)` is orthogonal to `ι(U)` because
  `⟪ι (A (z - w)), ι u⟫ = ⟪ι z - Q ι z, ι (A u)⟫ = 0`.
- `norm_sub_starProjection_le_of_mem`: `‖x - Q x‖ ≤ ‖x - u‖` for `u` in the subspace
  (`Submodule.starProjection_minimal`).

## The elliptic operator

- `harrisUnitaryLieModelInclusion_mem_realForm`: the inclusion of `Y ∈ HarrisUnitaryLieModel`
  lies in `harrisUnitaryRealForm`.
- `inner_smoothEmbedding_realRightAction`: `⟪ι (D_Y f), ι g⟫ = -⟪ι f, ι (D_Y g)⟫`, from
  `D_Y = π(Y)` (`harrisUnitaryRealRightAction_eq_lie`) and the skew-symmetry
  `inner_smoothEmbedding_lie_add` of `HarrisUnitarySmoothDifferential`.
- `inner_smoothEmbedding_squareSum`, `inner_smoothEmbedding_squareSum_pow`: `D` and its powers
  are symmetric; `re_inner_smoothEmbedding_squareSum_self`:
  `Re ⟪ι (D f), ι f⟫ = -∑_k ‖ι (D_{Y_k} f)‖²`.
- `inner_smoothEmbedding_aeval_squareSum`: `⟪ι (q(D) f), ι g⟫ = ⟪ι f, ι (q̄(D) g)⟫`, where `q̄`
  is `q` with conjugated coefficients; `map_conj_mul_map_conj`: `r = p p̄` satisfies `r̄ = r`,
  so `r(D)` is symmetric.
- `squareSum_mem`: `D` preserves the smooth functions with class in a closed invariant subspace.
- `exists_finite_compact_stable`: every element `y` of a `K`-stable subspace `M ≤ V` lies in a
  finite-dimensional `K`-stable subspace of `M`, namely the span of its `K`-translates, which is
  finite-dimensional because `y` is compact-finite.
- `squareSum_mem_of_compact_stable`: `D` preserves every `K`-stable subspace `U ≤ V`. On `V` the
  Casimir operator is a scalar `c` (`exists_harrisUnitaryCasimir_eq_smul`), so `D` restricts to
  `c - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})` (`harrisUnitarySquareSumOperator_restrict`),
  which preserves `K`-stable subspaces (`isPiStable_harrisUnitaryCompactSquare`, applied to the
  subspace of functions `Unit → V` with value in `U`).
- `exists_norm_realRightAction_sq_le`: for every `Y` there is `C ≥ 0` with
  `‖ι (D_Y f)‖² ≤ C ∑_k ‖ι (D_{Y_k} f)‖²`. Write `Y = ∑ a_k Y_k` (the family spans) and use
  the triangle and Cauchy–Schwarz inequalities, with `C = ∑ a_k²`.

## Main results

- `starProjection_closure_map_mem` (**closure recovery**): let `M ≤ V` be `K`-stable and `W`
  the closure of `ι(M)`. Then the orthogonal projection onto `W` maps `ι y` into `ι(M)` for every
  `y ∈ V`. Put `y` in a finite-dimensional `K`-stable, hence `D`-stable, subspace `U ≤ V`. Let `p`
  be the characteristic polynomial of `D` on `U` and `r = p p̄`, so that `r` is monic,
  `r̄ = r` and `r(D) y = 0`. Let `N = ker r(D) ∩ ι⁻¹(H)`. It is finite-dimensional because the
  kernel of `r(D)` on `S∞` is (`finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel`,
  elliptic regularity on the compact quotient). Every element of `M` lies in a
  finite-dimensional `r(D)`-stable subspace of `M`, so the abstract lemmas apply with `A = r(D)`
  and `S = ι⁻¹(H)`, and `y ∈ N`.
- `exists_constituent_graph_approx` (**graph-norm approximation**): assume
  `H ≤ closure(ι(V))`. For `z` with `ι z ∈ H` and `η > 0` there is `v ∈ V` with
  `‖ι z - ι v‖ ≤ η` and `∑_k ‖ι (D_{Y_k} (z - v))‖² ≤ η²`. Choose `v₁, v₂ ∈ V` with
  `‖ι z - ι v₁‖ < η` and `‖ι (D z) - ι v₂‖ < η`, and let `U` be the sum of the spans of their
  `K`-translates, a finite-dimensional `D`-stable subspace of `V`. With `Q` the projection onto
  `ι(U)`, `Q ι z = ι w` and `Q ι (D z) = ι (D w)` for some `w ∈ U`, so both errors are at most
  `η`. Then `∑_k ‖ι (D_{Y_k}(z - w))‖² = -Re ⟪ι (D (z - w)), ι (z - w)⟫ ≤ η · η`.

## Source and provenance

The module serves the proof of Harish-Chandra's irreducibility theorem in the form of
N. Wallach, *Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988,
Theorem 3.4.11, printed pp. 85–86. Wallach's proof uses analyticity of the `K`-finite vectors
(Theorem 3.4.9 and Proposition 1.6.6) to see that the closure of a `(𝔤, K)`-submodule is
`G`-invariant, and admissibility (Theorem 3.4.10) to recover the submodule from its closure
isotypic component by isotypic component. The route here is derived for the Library and avoids
both analyticity and `K`-types. The finite-dimensional kernels of the elliptic operator
`∑ Y_k²` give the recovery, and the graph-norm approximation stands in for the density of
`K`-finite vectors in the smooth vectors.
