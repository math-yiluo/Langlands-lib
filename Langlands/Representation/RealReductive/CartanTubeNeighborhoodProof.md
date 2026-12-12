# Small Cartan tubes around the maximal compact subgroup: proof

Module `Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof`.

The module proves `CartanTubeNeighborhoodStatement R` (theorem `cartanTubeNeighborhood`): for
a Casimir form `B` and a neighbourhood `W` of the maximal compact subgroup `K`, there is
`ε > 0` with `R.cartanTube B r = K · exp({X ∈ 𝔭 : B(X, X) ≤ r²}) ⊆ W` whenever `|r| < ε`. The
argument is the one the statement's page describes: compactness of `K`, continuity of
multiplication and of the exponential, and comparison of the form `B`, positive definite on
`𝔭`, with a norm on the finite-dimensional space `𝔤`.

## Statements

For a real topological vector space `E` that is finite-dimensional, Hausdorff, a topological
additive group and has continuous scalar multiplication:

- `continuous_bilinForm_apply_self β`: the quadratic form `X ↦ β(X, X)` of a bilinear form
  `β` on `E` is continuous.
- `exists_forall_mem_of_bilinForm_lt_sq β P hβ hU`: if `β(X, X) > 0` for every nonzero vector
  `X` of a subspace `P`, then for every neighbourhood `U` of `0` there is `ε > 0` such that
  every `X ∈ P` with `β(X, X) < ε²` lies in `U`.

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`:

- `cartanTubeNeighborhood R : CartanTubeNeighborhoodStatement R`.

## Proof

`continuous_bilinForm_apply_self`: with the basis `b = Module.finBasis ℝ E`,
`β(X, X) = ∑ⱼ b.coord j X · β(X, b j)`, a finite sum of products of linear functionals; a
linear map on a finite-dimensional Hausdorff space is continuous
(`LinearMap.continuous_of_finiteDimensional`).

`exists_forall_mem_of_bilinForm_lt_sq`: let `e : E ≃L[ℝ] (Fin n → ℝ)` be the coordinate map
of `Module.finBasis ℝ E` (`Module.Basis.equivFunL`), and `‖e X‖` the sup norm of the
coordinates.

1. Since `e.symm` is continuous at `0`, there is `δ > 0` with `e.symm (ball 0 δ) ⊆ U`.
2. The set `S = {X ∈ P : ‖e X‖ = δ}` is compact: it is the intersection of the preimage of
   the sphere of radius `δ` under the homeomorphism `e` with the closed subspace `P`
   (`Submodule.closed_of_finiteDimensional`).
3. There is `m > 0` with `m ≤ β(X, X)` on `S`: if `S` is empty take `m = 1`; otherwise the
   continuous function `β(X, X)` attains its minimum on `S` at some `X₀`, which is nonzero
   because `‖e X₀‖ = δ > 0`, so the minimum is positive.
4. Take `ε = √m`. Let `X ∈ P` with `β(X, X) < m`. If `‖e X‖ ≥ δ`, then `t = δ / ‖e X‖` lies
   in `(0, 1]`, `t • X ∈ S`, and `m ≤ β(t X, t X) = t² β(X, X) ≤ β(X, X)` since
   `β(X, X) > 0`, a contradiction. So `‖e X‖ < δ` and `X = e.symm (e X) ∈ U`.

`cartanTubeNeighborhood`: let `O` be an open set with `K ⊆ O ⊆ W`
(`mem_nhdsSet_iff_exists`). The map `(g, X) ↦ g · exp X` from `G × 𝔤` to `G` is continuous
(`RealReductiveGroup.continuous_exp`) and sends `K × {0}` into `O` (`exp 0 = 1`). As `K` is
compact (`RealReductiveGroup.isCompact_maximalCompact`), the tube lemma
(`generalized_tube_lemma`) gives an open neighbourhood `v` of `0` in `𝔤` with
`k · exp X ∈ O` for all `k ∈ K` and `X ∈ v`. The form `B` is positive on the nonzero vectors
of `𝔭` (`CasimirForm.pos_of_mem_pSpace`), so `exists_forall_mem_of_bilinForm_lt_sq` gives
`ε > 0` with `X ∈ v` whenever `X ∈ 𝔭` and `B(X, X) < ε²`. If `|r| < ε` and
`g = k · exp X` with `k ∈ K`, `X ∈ 𝔭` and `B(X, X) ≤ r²`, then `B(X, X) < ε²`, so
`g ∈ O ⊆ W`.

The norm structure of `𝔸` (`moduleNormedRing`, `moduleNormedAlgebra`, as local instances)
supplies the topological vector space instances of `𝔤` used here.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §7, where the support of a regularized measure is placed in a neighbourhood of `K`.
The proof above is a standard compactness argument.
