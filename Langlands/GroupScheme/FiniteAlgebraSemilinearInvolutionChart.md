# Matrix charts of a semilinear involution

This module computes the unit isomorphism induced by a semilinear
anti-involution (module `Langlands.GroupScheme.FiniteAlgebraSemilinearInvolution`)
in matrix charts: up to an inner automorphism it is the entrywise coefficient
isomorphism followed by the inverse transpose. This is the local form of
Clozel's description of his involution at almost all places (Clozel 1991,
proof of Corollary 3.4, p. 108: up to inner conjugation, the composite of the
Galois automorphism and `g ↦ ᵗg⁻¹`).

## Results

Let `σ : SemilinearInvolution k A`.

- `tensorMap_smul`: for a compatible ring homomorphism `κ : R →+* R'`,
  `tensorMap κ hκ (c • x) = κ c • tensorMap κ hκ x` for `c : R`, that is, the
  tensor map is `κ`-semilinear for the scalars of the left factor. (On
  `c • (y ⊗ a) = (c y) ⊗ a` both sides are `κ c κ y ⊗ σ a`.)
- `exists_matrixChart_unitsEquiv`: let `R`, `R'` be fields that are
  `k`-algebras, `κ : R ≃+* R'` compatible, and
  `s : R ⊗[k] A ≃ₐ[R] M_n(R)`, `s' : R' ⊗[k] A ≃ₐ[R'] M_n(R')` matrix
  charts. Then there is `g ∈ GL_n(R')` such that for every unit `u` of
  `R ⊗[k] A`,

  `s' (unitsEquiv κ hκ u) = g · ι(κ(s u)) · g⁻¹`,

  where `κ(·)` is `Matrix.GeneralLinearGroup.map κ` (entrywise application)
  and `ι = GeneralLinear.inverseTranspose n R'`.

## Proof

Write `Ψ = tensorMap κ hκ` and `m` for entrywise application of `κ⁻¹` to
matrices over `R'`. The map `χ(Y) = (s' (Ψ (s⁻¹ (m Y))))ᵀ` is an `R'`-algebra
endomorphism of `M_n(R')`: `Ψ` and transposition both reverse products, so
their composite preserves them; it preserves `1` and sums; and it is
`R'`-linear because `m` is `κ⁻¹`-semilinear and `Ψ` is `κ`-semilinear
(`tensorMap_smul`). It is injective (each factor is), hence bijective by
finite dimension over `R'`. By the Skolem–Noether theorem for matrix algebras
(`Langlands.MatrixAlgebra.exists_unit_conj_of_algEquiv`) there is `U ∈ GL_n(R')`
with `χ(Y) = U Y U⁻¹`. Taking `Y = κ(W)` gives
`s' (Ψ (s⁻¹ W)) = (U⁻¹)ᵀ κ(W)ᵀ Uᵀ` for every `W ∈ M_n(R)`. Since the unit
map sends `u` to the unit with value `Ψ(u⁻¹)`, applying this to
`W = s(u)⁻¹` gives the formula with `g = ι(U) = (U⁻¹)ᵀ`.
