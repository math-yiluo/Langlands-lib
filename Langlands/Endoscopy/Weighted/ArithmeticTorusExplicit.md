# Explicit evaluation of the normalized torus cocycle

`Langlands.Endoscopy.Weighted.ArithmeticTorusExplicit` writes the points of a torus that
come from a unit-valued function on a finite Galois group in one explicit form, and records
how this form behaves. The computation of the arithmetic Frobenius value of the
cup-normalized torus class (`ArithmeticTorusClassStatement`) uses it.

## Setting

`F ⊆ E ⊆ L` are fields with `E/F` normal and `Gal(E/F)` finite. `T` is a commutative group
scheme over `F`, and `x` is a cocharacter of `T` over `E`. For `c : Gal(E/F) → Additive Lˣ`,
`permutationPoint F E L T x c` is the point of `T(L)`

  `∏_{r ∈ Gal(E/F)} (r·x)_L (c r)`,

where `(r·x)_L` is the Galois translate `r·x` extended from `E` to `L`
(`extendGeometricCocharacters`). In Lean it is the image under `coefficientEvaluation F L T`
of `∑ r, c r ⊗ (r·x)_L`. If `T` is a split torus, these are the points of `T(L)` coming from
the induced module `Ind_{Gal(E/F)} L^×`, so the module computes with such points without
building the Weil restriction `Res_{E/F} 𝔾_m`.

## Results

- `permutationPoint_add`, `permutationPoint_zero`, `permutationPoint_neg`,
  `permutationPoint_sub`: `c ↦ permutationPoint F E L T x c` is a group homomorphism from
  `Gal(E/F) → Additive Lˣ` to `T(L)`.
- `permutationPoint_const`: if `∑_r r·x = 0`, a constant function gives the identity point.
- `unitsRepresentation_ρ_eq_map`: the action of `σ ∈ Gal(L/F)` on `unitsRepresentation F L`
  is `Units.map σ`.
- `unitsGaloisLinear F L σ`: this action as a linear map over `ULift ℤ`.
  `coefficientEvaluation_map_galois`: `coefficientEvaluation F L T` intertwines
  `unitsGaloisLinear F L σ ⊗ σ` on `Additive Lˣ ⊗ X_*(T_L)` with the Galois conjugation
  `GaloisPoint.conjugate F L T.toGrp σ` on `T(L)`. The proof is by induction on tensors from
  `coefficientEvaluation_galois_tmul`.
- `permutationPoint_conj`: for `L/F` normal, `T` split over `L` and `E` containing a unit of
  infinite order, conjugating `permutationPoint F E L T x c` by `h ∈ Gal(L/F)` gives the
  permutation point of `r ↦ h(c(g⁻¹ r))`, where `g` is the restriction of `h` to `E`.
- `relativeExtend_normZeroCochain`: for a `2`-cocycle `a` of `Gal(E/F)` with values in
  `E^×`, the value at `g` of the norm-zero cochain `Tate.normZeroCochain` of `a` and `x`,
  evaluated on `T` and extended to an overfield `K` of `L`, is the extension to `K` of the
  permutation point over `L` of `r ↦ a(g, g⁻¹ r)`. This rewrites the explicit Tate–Nakayama
  cocycle in permutation form.

## Proof notes

`Finset` sums are pushed through the Galois conjugation on the tensor side: the sum is
moved into `Additive Lˣ ⊗ X_*(T_L)`, where `TensorProduct.map` is linear, and only then
evaluated. This avoids rewriting sums inside `Additive (T(L))` along the additive form of
`GaloisPoint.conjugate`.
