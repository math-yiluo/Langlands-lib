# Algebra of the second transfer factor

Let `E/F` be a cyclic extension of degree `d` with generator `σ`
(`IsCyclicAlgebra σ d`), and `m ∈ ℕ`. For `γ ∈ GL_m(E)` write `r(x, y)` for
the resultant of the characteristic polynomials (`charpolyResultant`) and
`Δ̃(γ) = ∏_{0 ≤ i < j < d} r(σ^i γ, σ^j γ)` (`cyclicResultantProduct`), as in
Henniart–Herb, *Automorphic induction for GL(n)*, §3.2 (printed p. 139).

## Statements

* `cyclicEmbeddings h : Fin d ≃ Aut_F(E)`, `i ↦ σ^i` (`cyclicEmbeddings_apply`).
* `cyclicRestrictionCoordinates h m : E ⊗_F E^m ≃ E^{m × d}` (`cyclicRestrictionCoordinates_tmul`), and
  `toLin'_blockDiagonal_apply`.
* `charpoly_restrictionMatrixAlgHom h b A`: over `E`, the characteristic
  polynomial of `restrictionMatrixAlgHom b m A` is
  `∏_{i < d} charpoly(σ^i(A))`.
* `orderedPairProduct R = ∏_{i < j} R i j`, with
  `orderedPairProduct_dropFirst`, `orderedPairProduct_dropLast`, and
  `cyclicResultantProduct_eq` (`Δ̃` is this product).
* `charpolyResultant_entrywiseAut`: `r(τx, τy) = τ(r(x, y))`;
  `charpolyResultant_swap`: `r(x, y) = (-1)^{m²} r(y, x)`;
  `neg_one_pow_rank_square`: `(-1)^{m²} = (-1)^m`.
* `cyclicResultantProduct_map_generator`:
  `σ(Δ̃(γ)) = (-1)^{m(d-1)} Δ̃(γ)`.
* `exists_algebraMap_eq_mul_cyclicResultantProduct`: if `Δ̃(γ) ≠ 0`,
  `e₀ ≠ 0` and `σ e₀ = (-1)^{m(d-1)} e₀`, then `e₀ Δ̃(γ)` is the image of a
  nonzero element of `F`.

## Proof

`CyclicInductionCharpoly` gives the characteristic polynomial in restriction-of-scalars coordinates. `CyclicInductionResultant` gives the generator sign. The scalar descent below uses these identities and assumes `Δ̃(γ) ≠ 0` directly.

1. *Characteristic polynomial.* Since `E/F` is Galois,
   `E ⊗_F E ≅ E^{Aut_F(E)}` (`Algebra.SeparableTensor.embeddingEvaluation`),
   so `E ⊗_F E^m ≅ E^{m × d}` with the `i`-th block given by `σ^i`. Under
   this isomorphism, the base change to `E` of `v ↦ A v` becomes the block
   diagonal matrix with blocks `σ^i(A)`. Characteristic polynomials are
   invariant under base change and conjugation, and that of a block diagonal
   matrix is the product (`CentralSimple.charpoly_blockDiagonal`).
2. *Resultants.* Applying `τ` to the entries of `x` applies `τ` to the
   coefficients of its characteristic polynomial, and the resultant commutes
   with ring homomorphisms (`Polynomial.resultant_map_map`). Swapping
   arguments gives the sign `(-1)^{m·m}` (`Polynomial.resultant_comm`).
3. *Shift.* `σ` maps `r(σ^i γ, σ^j γ)` to `r(σ^{i+1} γ, σ^{j+1} γ)`. The
   pairs with `j = d - 1` go to `r(σ^{i+1} γ, γ)`, which is `(-1)^{m²}` times
   a factor of `Δ̃(γ)`; there are `d - 1` such pairs.
4. *Descent.* Then `σ(e₀ Δ̃(γ)) = e₀ Δ̃(γ)`, and the fixed elements of `σ`
   lie in `F` (`IsCyclicAlgebra`).
