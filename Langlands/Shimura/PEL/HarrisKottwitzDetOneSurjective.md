# Restriction to the determinant-one packet is bijective on classes

Fix the unitary data `D` over a CM extension `F/E`, Harris signature charts
`C` and the rank alternative `hr`. Write `I` for the real places of `E` and
`d` for the distinguished place, and assume `0 < n`. Fix a central character
`χ` of the coefficient `D.coefficientRepresentation ρ` and a functional `f`
that is a product highest-weight vector of weight `wt` for the dual
coefficient action `harrisCoefficientDualMatrixLie D C ρ`. Write `k i` for
the sum over `p` of `wt i p`. The square-integrability tests use a Haar
measure `μ` on the norm-one group and an s-finite Haar measure `μS` on
`HarrisDetOneProduct n d`.

## The scalar direction at a real place

`harrisCoefficientDualMatrixLie_harrisScalarLieDirection` shows that the
direction `harrisScalarLieDirection i` acts on the dual coefficient as
`k i` times the identity. That direction is the identity matrix at `i` and
zero at every other place, so the theorem is
`harrisCoefficientDualMatrixLie_placeIdentity` once its circle hypothesis
holds. The hypothesis needs, for every `u` on the unit circle, a central
real point of multiplier one whose matrices are `u • 1` at `i` and the
identity at the other places. Take the tuple `Pi.mulSingle i u` of circle
elements. `harrisSignatureCenterEquiv` sends it to a central element of
`HarrisUnitaryGroup n I d`; it is the scalar `u` at `i` and the identity
elsewhere. The inverse of the norm-one matrix chart
`harrisNormOneMatrixChart D C hr` takes it to a norm-one point. This point
is central in the norm-one group, hence central in the real points by
`mem_center_normOne_iff`. Its multiplier is one because the norm-one group
is the multiplier kernel, by `normOne_eq_multiplierKer`. Its matrices are
those of the original element by `harrisNormOneGroupChart_inclusion`.

## Lifting a determinant-one member

Let `T` be a realization in the determinant-one packet fibre for the scalar
exponents `k` and the restriction `ξ` of the dual coefficient action to the
traceless product. The fibre's root test and
`existsUnique_extendHarrisDetOneProductAction` give an action `π` of
`HarrisUnitaryGroup n I d` on `T.Space`. It restricts to `T.action` on
`HarrisDetOneProduct n d`, and each scalar circle tuple `z` acts through
`harrisScalarPowerCharacter k z`. The realization
`HarrisDetOneRealRepresentation.liftNormOne` composes `π` with the matrix
chart. Each norm-one packet test for this lift follows from the
corresponding test for `T`.

- Unitarity is `harrisDetOneLift_unitary`, evaluated at the chart image of
  a norm-one point.
- For square-integrability, the finite part of the lift is `T.finitePart`
  by `HarrisDetOneRealRepresentation.liftNormOne_finitePart`. The action
  `π` is jointly continuous by
  `isContinuousRepresentation_harrisDetOneProductRestrict_iff`, because its
  restriction is `T.action` and the power character is continuous.
  `memLp_harrisDetOneProductRestrict_iff_haar` turns square-integrability of
  the determinant-one coefficients into square-integrability of the
  coefficients of `π` for the Haar measure `harrisNormOneMatrixMeasure D C
  hr μ`. `harrisNormOneMatrixMeasure_memLp_iff` carries this back along the
  chart to the given Haar measure `μ` on the norm-one group.
- The central character test reduces, by
  `harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower`, to the
  values on the scalar circles. Since the chart composed with its inverse
  is the identity, these are the values `harrisScalarPowerCharacter k z`.
- The infinitesimal character test is
  `HarrisDetOneRealRepresentation.liftNormOne_commonCharacter_iff` applied
  to the dual coefficient action. Its hypothesis on the scalar directions
  is the theorem of the previous section. The resulting traceless
  condition is the fibre's infinitesimal character test for `T`.

## Surjectivity and bijectivity

`harrisNormOnePacketToDetOne_surjective` shows that every class in the
determinant-one packet is the image of the class of the lifted member. The
restriction of the lift to `HarrisDetOneProduct n d` is `π` evaluated at
the chart image of the chart inverse of the determinant-one inclusion. This
is `π` on the inclusion, which equals `T.action`. So the identity map of
`T.Space` is an equivalence between the restriction and `T`.

`harrisNormOnePacketToDetOne_bijective` combines this with the injectivity
`harrisNormOnePacketToDetOne_injective`. Under the hypotheses above,
restriction from the norm-one packet classes to the determinant-one packet
classes is a bijection. `harrisNormOnePacketDetOneEquiv` is this bijection
as an equivalence `Equiv.ofBijective`, and
`harrisNormOnePacketDetOneEquiv_apply` records that it applies
`harrisNormOnePacketToDetOne`.
