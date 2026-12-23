# Lattice lemmas for the pairing term of (5.1) on the norm-one torus

Module: `Langlands.Endoscopy.Rigid.SL2PairingLattice`, namespace `Langlands.Endoscopy.Rigid`.

Facts about the cocharacter lattices `Y = X_*(S) = Ylat F K S` of tori over a field `F` with
separable closure `K`, about the norm-one torus `E¹` of a quadratic extension `E/F` embedded in
`K` by `τ`, and about `Ȳ_+ = X_*(S̄) / I X_*(S)` (T. Kaletha, *Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), §4.1). They are used by
`Langlands.Endoscopy.Rigid.SL2FactorProof`.

## Divisibility and torsion

- `exists_zsmul_eq_of_cocharacterPoints_eq_one`: for a split torus `A` over `K` and a primitive
  `n`-th root of unity `ζ`, a cocharacter `c` with `c(ζ) = 1` is divisible by `n`. Every
  character `χ` gives `ζ^{⟨χ, c⟩} = 1` (`CocharacterUniformizer.rationalCharacterEval_cocharacterPoints`),
  so `n` divides every `⟨χ, c⟩`, and `χ ↦ ⟨χ, c⟩ / n` is a cocharacter `d` with `c = n d`
  through the perfect pairing `cocharacterDualEquiv`.
- `exists_zsmul_eq_of_cocharacterEval_eq_one`: for a torus `S` over `F` of characteristic `0`,
  a cocharacter `λ` with `λ(x) = 1` for every `x ∈ μ_n(K)` lies in `n X_*(S)`. `K` contains a
  primitive `n`-th root of unity (`HasEnoughRootsOfUnity.exists_isPrimitiveRoot`), `S` splits
  over `K` (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`), and
  `cocharacterEval` agrees with the evaluation of cocharacters of the base change through
  `GaloisPointComparison.baseChangeCoeffEquiv`.
- `zsmul_cancel_of_isTorus`: `X_*(S)` is torsion-free (`n y = n z` with `n ≠ 0` gives `y = z`),
  through the same perfect pairing.

## Functoriality

`latticeMap_comp`, `latticeMap_id`, `latticeEquiv` (an isomorphism of commutative group schemes
gives an isomorphism of cocharacter lattices) and `latticeMap_torusAction` (`latticeMap f` is
Galois-equivariant, by `Geometry.Building.Kottwitz.geometricCocharacterMap_galois`).

## The norm-one torus

- `normOne_torusAction`: for `S ≅ E¹`, `σ ∈ Γ` acts on `X_*(S)` trivially if
  `σ⁻¹ ∘ τ = τ` and by `-1` otherwise; transported from
  `LocalDuality.quadratic_cocharacter_action` along `latticeEquiv`.
- `normOneCoordinate`: `X_*(S) ≃ ℤ`, transported from `LocalDuality.quadraticCoordinate`.
- `quadraticSubgroup h₂ τ`: `Gal(K/τ(E))`, as an open normal subgroup of `Gal(K/F)`, with
  `quadraticSubgroup_index` (index `2`, by `IntermediateField.finrank_eq_fixingSubgroup_index`)
  and `mem_quadraticSubgroup` (`σ ∈ Gal(K/τ(E))` iff `σ⁻¹ ∘ τ = τ`).

## Torsion classes of `Ȳ_+`

- `augmentationImage_le_range`: `I X_*(S) ⊆ q_* X_*(S)`, since `σ(q_* y) - q_* y = q_*(σ y - y)`.
- `exists_pnat_smul_mem_range`: a representative `ȳ` of a torsion class of `Ȳ_+` has a positive
  multiple in `q_* X_*(S)`.
- `torusAction_eq_of_zsmul_mem_range`: if `σ` acts on `X_*(S)` by a sign `ε(σ)`, it acts by
  `ε(σ)` on every `ȳ` with a nonzero multiple `n ȳ = q_* l` (apply `σ` to `q_* l` and cancel `n`
  in the torsion-free `X_*(S̄)`).
- `sum_quot_torusAction_eq_zero`: if `σ` acts on `ȳ` by `1` on a subgroup of index `2` and by
  `-1` off it, the sum of the translates of `ȳ` over the two cosets is `0`.
