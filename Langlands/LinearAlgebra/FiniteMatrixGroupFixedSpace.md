# Fixed spaces of a finite matrix group in two specializations

The module `Langlands.LinearAlgebra.FiniteMatrixGroupFixedSpace` (namespace
`Langlands.FiniteMatrixGroup`) proves that a finite group of invertible matrices over a
commutative ring `R` has fixed spaces of the same dimension after base change along two ring
homomorphisms `ψ₁ : R →+* k₁`, `ψ₂ : R →+* k₂` to fields in which the order of the group is
nonzero, provided `ψ₁` is injective. It imports only Mathlib.

The typical case is `R` the ring of integers of a finite extension of `ℚ_ℓ`, `ψ₁` its inclusion
in an algebraic closure of `ℚ_ℓ` and `ψ₂` its reduction to the residue field (or to a finite
quotient field of it), with the group of order prime to `ℓ`: the invariants of a finite group of
order prime to `ℓ` acting on a lattice have the same dimension in characteristic `0` and in
characteristic `ℓ`. The proof does not need the order of the group to be invertible in `R`.

## Definitions

- `fixedSpace ψ S`, for `ψ : R →+* k` and a subgroup `S` of the units `(Matrix n n R)ˣ`: the
  `k`-subspace of `n → k` of the vectors `x` with `(s.map ψ) *ᵥ x = x` for every `s ∈ S`
  (`mem_fixedSpace`).
- `groupSum S`, for `S` finite: the matrix `Σ_{s ∈ S} s` over `R`.

## Results and proofs

- `charpoly_smul_one`: the characteristic polynomial of the scalar endomorphism `c • 1` of a
  finite-dimensional `k`-vector space `V` is `(X - c) ^ dim V`. Proof: by
  `LinearMap.charpoly_sub_smul`, the characteristic polynomial of `c • 1 - c • 1 = 0` is that of
  `c • 1` composed with `X + c`; composing back with `X - c` gives the claim.
- `charpoly_eq_of_mul_self_eq_smul`: if `f ∘ f = c • f` with `c ≠ 0`, then
  `charpoly f = (X - c) ^ dim (range f) * X ^ dim (ker f)`. Proof: `c⁻¹ • f` is idempotent, so
  `range f` and `ker f` are complementary (`LinearMap.IsIdempotentElem.isCompl`); `f` acts on
  them by `c` and by `0`. Conjugating `f` by the isomorphism
  `range f × ker f ≃ V` (`Submodule.prodEquivOfIsCompl`) turns it into the product map of these
  two restrictions, and `LinearMap.charpoly_prodMap` with `charpoly_smul_one` and
  `LinearMap.charpoly_zero` gives the formula.
- `mul_groupSum`: `s * groupSum S = groupSum S` for `s ∈ S` (left multiplication by `s`
  permutes `S`).
- `groupSum_mul_self`: `groupSum S * groupSum S = |S| • groupSum S`.
- `fixedSpace_eq_range`: if `(|S| : k) ≠ 0`, then `fixedSpace ψ S` is the range of
  the matrix `(groupSum S).map ψ`. A fixed vector `x` is the image of `|S|⁻¹ • x`; conversely
  the image of the sum is fixed by `mul_groupSum`.
- `charpoly_groupSum_map`: if `(|S| : k) ≠ 0`, the image under `ψ` of the characteristic
  polynomial of `groupSum S` is `(X - |S|) ^ dim (fixedSpace ψ S) * X ^ d` for some `d`.
  Proof: `Matrix.charpoly_map` and `Matrix.charpoly_toLin'` reduce this to the endomorphism
  `toLin' ((groupSum S).map ψ)`, which satisfies `f ∘ f = |S| • f` by `groupSum_mul_self`;
  apply `charpoly_eq_of_mul_self_eq_smul` and `fixedSpace_eq_range`.
- `finrank_fixedSpace_eq` (main result): for `ψ₁` injective, `S` finite, and
  `(|S| : k₁) ≠ 0`, `(|S| : k₂) ≠ 0`,
  `finrank k₁ (fixedSpace ψ₁ S) = finrank k₂ (fixedSpace ψ₂ S)`. Proof: since `ψ₁` is
  injective, `Polynomial.map ψ₁` is injective, so `charpoly_groupSum_map` for `ψ₁` determines
  the characteristic polynomial of `groupSum S` over `R` itself:
  `(X - |S|) ^ r₁ * X ^ d₁` with `r₁ = dim (fixedSpace ψ₁ S)`. Mapping this by `ψ₂` and
  comparing with `charpoly_groupSum_map` for `ψ₂`, the multiplicity of the root `|S| ≠ 0` in
  `k₂` gives `r₁ = r₂`.

## Origin and use

This is the standard averaging argument for invariants of a finite group whose order is
invertible in the field (the projector `|G|⁻¹ Σ_g g` onto the invariants, as in the proof of
Maschke's theorem), arranged so that only the sum `Σ_g g` over `R` is used. The
dimension of the invariants over each field is read off the characteristic polynomial of this
sum, which is defined over `R`. In Laumon 1987 (Lemme (2.1.2.2), p. 152, and the definition
(2.1.2.5) of the Swan conductor) the wild inertia group, a pro-`p` group, acts on a lisse
`ℓ`-adic sheaf through a finite `p`-group, `p ≠ ℓ`. Applied to the matrices of this finite group
on a lattice, the result shows that the invariants of the upper ramification groups `G^v`,
`v > 0`, have the same dimension on the `ℓ`-adic representation and on a reduction of the
lattice modulo an ideal of `𝒪_E`, so that the two have the same Swan conductor.
