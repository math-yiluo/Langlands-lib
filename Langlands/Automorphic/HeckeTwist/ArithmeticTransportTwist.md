# Hecke determinant twists under arithmetic transport

Module `Langlands.Automorphic.HeckeTwist.ArithmeticTransportTwist`, namespace
`Langlands.Automorphic`.

Let `e : K ≃+* L` be an isomorphism of number fields and `χ` a Hecke character of `L`.

## The archimedean shift

The twist `T ⊗ (χ ∘ det)` of an operator realization acts on the enveloping algebra through the
shift `heckeEnvelopingShift n χ`. This is the automorphism `U ↦ U + dχ_∞(U)` attached to the
derivative of the archimedean determinant character. When `χ` has infinite order this shift is in
general nontrivial.

- `infiniteDeterminantCharacter_comap`: the archimedean determinant character of `comap e χ` is
  that of `χ` composed with the transport `AdelicGLTransport.infiniteEquiv`. This is a case of
  `determinantTwistScalar_comap`.
- `infiniteEquiv_eq_map`: `infiniteEquiv n e g` is the entrywise image of `g`.
- `smoothComap_characterFunction_infiniteDeterminantCharacter`: the same statement for the character
  as a smooth function.
- `characterDifferential_comap`, `complexCharacterDifferential_comap`: the derivatives at the
  identity correspond under `realLieEquiv` and `complexLieEquiv`. The proof applies the Library's
  `ArchimedeanDifferentialTransport.smoothComap_smoothDifferential` to the character function. It
  then uses `smoothDifferential_characterFunction`, which says the directional derivative of a
  character is the character times its derivative at `1`, and evaluates at `1`.
- `envelopingEquiv_heckeEnvelopingShift`: transport of enveloping algebras intertwines the shift of
  `comap e χ` with that of `χ`. The two algebra maps agree on the generators `U`: both send `U` to
  the transported generator plus `dχ_∞(U)`.

## Transport of twists

- `determinantTwistScalar_eq_adelicDeterminant`: the scalar of the determinant twist is the value of
  the adelic determinant character.
- `OperatorRealization.conjugate_twist_equation`: an operator equation `B' q = c q B`, conjugated by
  a linear equivalence and by the two multiplication isomorphisms.
- `OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist`: if `φ` transports `S` (over
  `K`) to `T` (over `L`), then `q_T ∘ φ ∘ q_S⁻¹` transports `S ⊗ (comap e χ ∘ det)` to
  `T ⊗ (χ ∘ det)`. Here `q_S` and `q_T` are `heckeDeterminantTwistEquiv`. The three equations of
  `ArithmeticTransportEquations` are checked as follows:
  - finite adelic and standard compact: the scalars agree by `determinantTwistScalar_comap_ofFinite`
    and `determinantTwistScalar_comap_ofInfinite`;
  - enveloping algebra: by `envelopingEquiv_heckeEnvelopingShift`.
- `CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist`: for `σ ∈ Aut(L/F)` and a Hecke
  character `η` with `comap σ η = η`, the twist of a `σ`-stable cuspidal class by `η` is `σ`-stable.

## Provenance

This is the standard fact that a Galois-invariant Hecke character twists a Galois-stable
automorphic representation to a Galois-stable one, for the Library's operator realizations and
their arithmetic transport (`Langlands.Automorphic.ArithmeticTransportRelation`). The finite-order
case is the Library's `Unramified.cuspidalDeterminantTwistArithmeticComap`. This module removes the
finite-order hypothesis by transporting the archimedean shift. It is internal content.
