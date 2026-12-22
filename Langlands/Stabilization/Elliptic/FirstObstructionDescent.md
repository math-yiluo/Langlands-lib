# Descent of points from the geometric adeles

This module shows that an adelic point of an affine group scheme `G` over a number field `F`
whose image over the geometric adeles `F̄ ⊗_F 𝔸_F` is diagonal, that is, comes from a point
of `G(F̄)`, is the image of a rational point of `G`.

## Results

- `mem_range_algebraMap_of_tmul_eq`: for a field extension `K/k` and a `k`-algebra `A`, if
  `1 ⊗ a = b ⊗ 1` in `K ⊗_k A`, then `a` lies in the image of `k → A`. The proof chooses a
  `k`-linear functional `ψ` on `K` with `ψ(1) = 1` and applies `ψ ⊗ id` followed by the
  identification `k ⊗_k A ≅ A` to both sides.
- `exists_affineMap_ofId_eq_of_includeRight`: for an affine group scheme `G` over `k` and an
  injective structure map `k → A`, a point `x ∈ G(A)` whose image in `G(K ⊗_k A)` (along
  `a ↦ 1 ⊗ a`) equals the image of a point `y ∈ G(K)` (along `b ↦ b ⊗ 1`) is the image of a
  point of `G(k)`. Comparing the coordinate functions of both images, the previous lemma
  puts every coordinate of `x` in `k`, and `CocharacterDatum.exists_affineMap_eq` descends
  the point.
- `exists_extendSection_eq_affineMap`: a point of `G(F)`, read as a morphism from
  `Spec F` over `Spec F`, is a section of `G`, and its pullback to `A` under
  `extendSection` is the image of the point in `G(A)`.
- `exists_extendSection_of_extend_mem_range`: for an affine group scheme `G` over a number
  field `F` and `x ∈ G(𝔸_F)`, if the image of `x` under
  `TensorGaloisPoint.extend F F̄ 𝔸_F G` lies in the range of `geometricDiagonal F G`, then
  `x = extendSection F G 𝔸_F s` for a section `s` of `G`. It combines the two previous
  results with the injectivity of `F → 𝔸_F`
  (`NumberField.AdeleRing.algebraMap_injective`).
