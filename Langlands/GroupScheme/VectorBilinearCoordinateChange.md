# Quadratic coordinate changes of vector bilinear coordinate groups

Lean module: `Langlands.GroupScheme.VectorBilinearCoordinateChange`, namespace
`Langlands.GroupScheme.VectorBilinearCoordinate`.

Let `Coordinates c` be the group of pairs `(a, b)` with product
`(a, b) · (a', b') = (a + a', b + b' + β_c(a, a'))` (module `VectorBilinearCoordinateGroup`).
A map `(a, b) ↦ (M a, N b + q(a))`, with matrices `M`, `N` and a vector-valued quadratic form
`q`, is a homomorphism `Coordinates c → Coordinates d` when

`β_d(M a, M a') = N β_c(a, a') + β_q(a, a') + β_q(a', a)`.

This is an identity of coefficients, `IsQuadCompatible`. A coordinate change of this shape
appears in the construction of the integral models of the root groups of multipliable roots in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.4, pp. 699–701. There the
isomorphism (C.4.1), `(u, v) ↦ (u, v − u ū λ)`, from the unitary group `U_{L/K}` to `Y × Z`
subtracts a quadratic function of the vector coordinate `u` from the central coordinate. It
transports the group law to the law (C.4.2), whose central component has a bilinear correction
term. The general formulation is internal to the Library.

## Contents

- `matrixVec M a = (∑ᵢ aᵢ Mᵢₖ)ₖ`, additive (`matrixVec_add`, `matrixVec_zero`), and
  `quad q a = β_q(a, a)`.
- `IsQuadCompatible c d M N q`: for all `i j l`,
  `∑ₖₖ' Mᵢₖ Mⱼₖ' dₖₖ'ₗ = ∑ₘ cᵢⱼₘ Nₘₗ + qᵢⱼₗ + qⱼᵢₗ`.
  `form_matrixVec_of_isQuadCompatible` turns it into the identity of bilinear forms above.
- `Coordinates.quadMap M N q h : Coordinates c →* Coordinates d`, the map
  `(a, b) ↦ (M a, N b + q(a))`, with `vec_quadMap` and `center_quadMap`. It is multiplicative
  because `q(a + a') = q(a) + q(a') + β_q(a, a') + β_q(a', a)`.
- `IsQuadCompatible.map`: compatibility is preserved by ring maps applied to all the data.
- `Coordinates.quadMap_bijective`: for the same index types on both sides, `quadMap` is
  bijective when the linear maps `matrixVec M` and `matrixVec N` have two-sided inverses
  `matrixVec M'` and `matrixVec N'` (hypotheses `hM`, `hM'`, `hN`, `hN'`). The inverse is
  `(a', b') ↦ (M' a', N'(b' - q(M' a')))`.
- `Coordinates.quadMap_map`: `quadMap` commutes with ring maps applied to all of its data and
  to the coordinates.

## Proofs

All statements are identities of finite sums. They are proved by expanding `form` and
`matrixVec` and rearranging the sums.
