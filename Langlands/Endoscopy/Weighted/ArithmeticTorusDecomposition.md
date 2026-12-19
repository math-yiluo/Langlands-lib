# Decomposition of the normalized torus cocycle along the carry correction

`Langlands.Endoscopy.Weighted.ArithmeticTorusDecomposition` combines the permutation form of
the explicit Tate–Nakayama cocycle (`ArithmeticTorusExplicit`) with the cochain algebra of
`ArithmeticTorusCochain`. It writes the explicit cocycle as a corrected cocycle times a
coboundary. The proof of `ArithmeticComparison.arithmeticTorusClass` in
`ArithmeticTorusAssembly` uses it.

## Setting

`F ⊆ E ⊆ L` are fields with `E/F` normal and `Gal(E/F)` finite, `T` is a commutative group
scheme over `F` and `x` is a cocharacter of `T` over `E`. Write `ρ : Gal(L/F) → Gal(E/F)`
for restriction (`AlgEquiv.restrictNormalHom E`) and `P(c) = permutationPoint F E L T x c`
for the point of `T(L)` attached to `c : Gal(E/F) → Additive Lˣ`.

## Definitions

- `unitsGaloisRep F L`: the Galois action `h ↦ Units.map h` on `Additive Lˣ`, as a
  representation of `Gal(L/F)` over `ULift ℤ`. `unitsGaloisRep_apply` is its defining
  formula.
- `inflatedCochain F E L a`: a function `a : Gal(E/F) × Gal(E/F) → Additive Eˣ`, pushed to
  `L^×` along `E → L` and curried.

## Results

- `permutationPoint_shifted_decomp`: let `L/F` be normal, `T` split over `L`, `E` contain a
  unit of infinite order and `∑_r r·x = 0`. Let `χ : Gal(L/F) → ℤ/n`, `a'` and `β` be as in
  `ArithmeticTorusCochain`, and `h ∈ Gal(L/F)`. Then
  `P(r ↦ a'(ρ h, (ρ h)⁻¹ r)) = P(corrected h) · h(P(corr)) · P(corr)⁻¹`. The function
  `r ↦ a'(ρ h, (ρ h)⁻¹ r)` is `corrected h` plus the coboundary of `corr` plus the constant
  `β h`. The proof uses `permutationPoint_add`, `permutationPoint_sub`,
  `permutationPoint_const` (constants give the identity point) and `permutationPoint_conj`.
- `unitsGaloisRep_inflation`: for `h ∈ Gal(L/F)` and `v ∈ E^×`, `h(v) = (ρ h)(v)` in `L^×`,
  by `AlgEquiv.restrictNormal_commutes`.
- `inflatedCochain_cocycle`: if `a` is a `2`-cocycle of `unitsRepresentation F E`
  (`groupCohomology.cocycles₂`), then `a' = inflatedCochain F E L a` satisfies, for all
  `h₁ h₂ h₃ ∈ Gal(L/F)`,
  `h₁·a'(ρ h₂, ρ h₃) - a'(ρ(h₁h₂), ρ h₃) + a'(ρ h₁, ρ(h₂h₃)) - a'(ρ h₁, ρ h₂) = 0`.
  This is the cocycle hypothesis of `ArithmeticTorusCochain`. It is the image in `L^×` of the
  cocycle identity of `a` (`groupCohomology.mem_cocycles₂_iff`), with the action moved
  across by `unitsGaloisRep_inflation`.
- `restrictNormal_tower`: for `F ⊆ E ⊆ L ⊆ K` with `E/F` and `L/F` normal and
  `σ ∈ Aut(K/F)`, `(σ|_L)|_E = σ|_E`.
- `relativeExtend_normZeroCochain_decomp`: in the setting of
  `permutationPoint_shifted_decomp`, let `a` be a `2`-cocycle, `a' = inflatedCochain F E L a`,
  `K ⊇ L` with compatible towers and `σ ∈ Aut(K/F)`. Then the value at `σ|_E` of the
  norm-zero cochain `Tate.normZeroCochain` of `a` and `x`, evaluated on `T` and extended to
  `K`, is
  `ext_K(P(corrected (σ|_L))) · σ(B) · B⁻¹` with `B = ext_K(P(corr))`.
  The proof chains `relativeExtend_normZeroCochain`, `restrictNormal_tower`,
  `permutationPoint_shifted_decomp` and `GaloisPoint.relativeExtend_conjugate`.

## Origin

The decomposition is the usual comparison of cocycles: the inflated cocycle `a'` and the
cyclic carry cocycle of a uniformizer differ by the coboundary of `β`
(`ArithmeticTorusCarry.exists_carry_correction`). The corrected permutation cochain removes
the carry along `ker χ` by a choice of coset representatives. This module carries that
cochain identity over to points of `T`. In cohomology it says that the explicit
Tate–Nakayama cocycle of `x` is cohomologous to `σ ↦ ext_K(P(corrected (σ|_L)))`.
