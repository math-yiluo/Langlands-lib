# Arithmetic transport of norm-power twists

Module `Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport`. Its main results are:

- `Langlands.Automorphic.OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist_normPower`:
  for a field isomorphism `e : K ≃+* L` of number fields and a complex `s`, if `T` over `L` is
  an arithmetic transport of `S` over `K` along `e`, then the twist of `T` by
  `‖det‖^s = (HeckeCharacter.normPower L s) ∘ det` is an arithmetic transport of the twist of
  `S` by `‖det‖^s`. The same holds for cuspidal realizations
  (`CuspidalOperatorRealization.IsArithmeticTransport.heckeDeterminantTwist_normPower`).
- `CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist_normPower`: if the class of
  a cuspidal realization `T` over `L` is stable under `σ : L ≃ₐ[F] L` (`IsGaloisStable`), so
  is the class of its twist by `‖det‖^s`.
- The proposition `CuspidalGaloisStableSplitCentreTwistStatement.{uF, uE}` and its proof
  `cuspidalGaloisStableSplitCentreTwist`. Let `E : Type uE` be a number field with compact
  adele quotient, `σ` an automorphism of `E` over a field `F : Type uF`, and `T` a cuspidal
  realization of `GL_(r+1)` over `E`. Assume `T` has unitary central character and
  `σ`-stable class. Then there is a real `t` such that `‖·‖^(t i)` is unitary, and the twist
  of `T` by `‖det‖^(t i)` is trivial on the split centre `A_(GL_(r+1))`
  (`CuspidalPairPoles.IsTrivialOnSplitCentre`) and has `σ`-stable class.

## Mathematical content

Arithmetic transport along `e` replaces the action of `g` by that of `e(g)`, entrywise. The
character `‖det g‖^s` is invariant under this replacement, because `e` preserves the idelic
absolute value. So twisting by `‖det‖^s` commutes with transport: on the twisted spaces, the
original transport equivalence, conjugated by the twist identifications, again satisfies all
three transport equations.

The trace formula for `GL_(r+1)` is applied to representations on which the split centre
`A_(GL_(r+1))` (the positive real scalars) acts trivially. The last statement normalizes a
`σ`-stable cusp with unitary central character to this situation by a unitary twist, without
leaving the `σ`-stable classes.

## Proof

**Idelic absolute value.** The map `ideleEquiv e` fixes the positive real ideles
(`ideleEquiv_positiveRealIdeles_full`). Its infinite component sends the real scalar `t` to
`t`: this holds for rational `t` by `infiniteAdeleEquiv_diagonal` and in general by density of
`ℚ` in `ℝ` (`infiniteAdeleEquiv_infiniteRealEmbedding`). It also sends principal ideles to
principal ideles (`ideleEquiv_diagonal`). The two fields have the same degree over `ℚ`
(`RingEquiv.toRatAlgEquiv`). So `‖ideleEquiv e x‖_L` and `‖x‖_K` are continuous characters
that are trivial on principal ideles and agree on positive real ideles. By
`IdeleAbsoluteValue.eq_of_positiveRealIdeles` they are equal
(`IdeleAbsoluteValue.full_ideleEquiv`). Hence `‖det‖^s` is invariant under
`AdelicGLTransport.adelicEquiv n e` (`normPower_onIdeles_ideleEquiv`,
`normPower_adelicDeterminant_adelicEquiv`, using `AdelicGLTransport.determinant_adelicEquiv`).

**Archimedean differential.** By the previous paragraph, the archimedean determinant character
`(HeckeCharacter.normPower L s).infiniteDeterminantCharacter n` is invariant under the
transport of the infinite adelic group (`normPower_infiniteDeterminantCharacter_map`). So
arithmetic pullback `smoothComap n e` carries its smooth function to the corresponding
function over `K` (`smoothComap_normPower_characterFunction`). The published
`ArchimedeanDifferentialTransport.smoothComap_smoothDifferential` says that pullback
intertwines `realLieEquiv n e` with the directional derivatives. Evaluating at the identity
shows that the differential of the character is invariant under `realLieEquiv n e`
(`normPower_characterDifferential_realLieEquiv`). Tensor induction extends this to
`complexLieEquiv n e` (`normPower_complexCharacterDifferential_complexLieEquiv`). The
enveloping shift `heckeEnvelopingShift` of `‖det‖^s` and the transport
`ArchimedeanLieTransport.envelopingEquiv n e` are algebra homomorphisms out of a universal
enveloping algebra. On generators both composites give `U ↦ τU + dν(U)` (with `τ` the complex
Lie transport and `dν` the differential), so they commute by
`UniversalEnvelopingAlgebra.hom_ext` (`heckeEnvelopingShift_normPower_envelopingEquiv`).

**Transport equations.** `conj_apply_eq_of_smul` is a general fact about linear equivalences.
Let identifications `twS`, `twT` multiply two families of operators by the same scalar. Then
conjugating an intertwining equivalence `φ` by them intertwines the multiplied operators. It
is applied to the twist identifications `heckeDeterminantTwistEquiv`, whose action formulas are
`heckeDeterminantTwistEquiv_finite`, `_compact` and `_differential`:

- finite group: the scalars are the values of `‖det‖^s` at `d` and at its transport, equal by
  the first paragraph;
- compact group: both scalars are `1`, since `‖det‖^s` is trivial on the standard infinite
  compact subgroup (`RealPlaceNormPowerTwist.normPower_adelicDeterminant_compact`);
- enveloping algebra: the twist acts through `heckeEnvelopingShift`, which commutes with the
  transport by the previous paragraph.

This proves `ArithmeticTransportEquations.heckeDeterminantTwist_normPower` and its corollaries.
Galois stability is arithmetic transport along `σ.toRingEquiv` of a class to itself
(`IsoClass.isArithmeticTransport_isoClass_iff`).

`cuspidalGaloisStableSplitCentreTwist` combines `cuspidalUnitaryNormPowerTwist` (module
`Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist`) with Galois stability of the twist.
