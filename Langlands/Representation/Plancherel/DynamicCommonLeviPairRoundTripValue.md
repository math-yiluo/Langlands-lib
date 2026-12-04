# The canonical scalar against the dual round trip of a common-Levi pair

Let `χ` be a cocharacter of `G` with literal Levi `M(F)`, and let `ψ`, `ψ'`
be cocharacters with the same centralizer and opposite parabolics. This
module proves that, at the trivial unramified character, the value of the
reciprocal of the canonical opposite scalar of `ψ` is inverse to the scalar of
the round trip `P(ψ) → P(ψ') → P(ψ)` of compact intertwining integrals on
the smooth contragredient. The test vector and functional live on the compact
picture of `P(ψ)`, where this round trip starts and ends. This is the scalar
identity behind the comparison after equation (10) of Waldspurger, *La formule
de Plancherel pour les groupes p-adiques*, VI.4.1(ii), printed p. 313, where
the coefficient `µ(ω)` is compared with the inverse of `j(ω)`.

## The reciprocal value of a transported inverted fraction

The first section works with two connected reductive groups `H`, `G` and an
isomorphism `e : H ≅ G`. Write `Φ e` for the induced isomorphism of the
function fields of unramified characters
(`rationalUnramifiedFunctionFieldEquiv`) and `ι` for inversion of the
parameter on the function field of `H`
(`rationalUnramifiedFunctionFieldInversion`).

- `unitaryValue_inv_transport_inversion_mul`: let `f = a / b` with `a`, `b`
  regular and `b(1) ≠ 0`. If `Φ e (ι f)` is nonzero and its reciprocal is
  regular on the unitary characters, the value of that reciprocal at the
  trivial character (`rationalUnitaryValue`) times `a(1) / b(1)` is `1`.
  The proof writes the transport of `ι f` as the fraction of the transported
  inverted numerator and denominator. Both take the values `a(1)` and `b(1)`
  at the trivial character, since inversion and restriction along `e` fix it.
  It writes the reciprocal as a fraction `m / n` with `n(1) ≠ 0`. The
  product of the two fractions is `1` in the function field, and
  `rationalFunction_value_eq` evaluates both sides at the trivial character.
- `unitaryValue_inv_transport_composite_mul`: the same statement when `f` is
  the scalar `continuedCompositeRationalScalar` extracted by a vector and a
  functional from the composite `q ∘ p` of two continued operator families.
  The value `a(1) / b(1)` is then the coefficient
  `continuedCompositeScalar` of `q ∘ p` at the trivial character, provided
  it lies in the regular regions of `p` and `q`
  (`continuedCompositeRationalScalar_spec`).

## The canonical scalar times the dual round trip

The second section fixes `χ`, `ψ`, `ψ'` as above with
`P(ψ') = P(ψ)⁻` and `U(ψ') = U(ψ)⁻`, a compact open subgroup `K` in Iwasawa
position for `P(ψ)`, `P(ψ)⁻` and `P(ψ')`, stable under the projections of
`P(ψ)` and `P(ψ')` onto `M(F)`, the squared-modulus compatibilities of the
two common decompositions, and a smooth representation `X` of `M(F)` with
normalization data `D : LeviNormalization χ X`. These data make `X`
irreducible and square integrable modulo a split central subgroup.

- `scalar_ne_zero_of_pullback`: let `A` be a representation of a group `M`
  that is irreducible and square integrable modulo a central subgroup `C`,
  and let `e : Levi(ψ) ≃ M` be an isomorphism of topological groups. Then
  the canonical scalar of any opposite scalar data for the pullback of `A`
  along `e` is nonzero. The pullback is square integrable modulo the pulled
  back central subgroup (`isSquareIntegrableModCentralSubgroup_pullback`), so
  `DynamicOppositeSquareIntegrablePositivity.unitaryPositive_of_squareIntegrable`
  applies.
- `scalar_ne_zero`: the case of the representation
  `changeRepresentation χ ψ hψ X`, with `e` the inverse of the Levi change.
- `scalar_eq_transport_inversion`: for admissible `X` with an invariant
  positive definite form, compact vectors `φ` of `X` and `φ'` of the smooth
  contragredient, and `c` with `c ⟨φ, φ'⟩ = 1`, the canonical scalar of `X`
  for `ψ` equals `Φ (ι f)`. Here `f` is the scalar extracted by `φ'` and
  `c ⟨φ, ·⟩` from the composite `p₁ ∘ p₂` of continuations on the
  contragredient: `p₂` continues the compact integral from `P(ψ)` to `P(ψ')`
  and `p₁` the one back, so the composite acts on the compact picture of
  `P(ψ)`, which contains `φ'`. (In `continuedCompositeRationalScalar L … p₂ p₁`
  the first family is applied first.) Three results give the proof.
  `DynamicCommonLeviPairCanonicalTransport.conditionalCanonicalRationalScalar_change_eq_pairComposite`
  identifies the canonical scalar with the transport of the scalar of the
  round trip on `X` extracted by `φ` and `c ⟨·, φ'⟩`.
  `DynamicCommonLeviPairDual.continuedCompositeRationalScalar_pair_contragredient`
  identifies the latter with the inverted scalar on the contragredient.
  `rationalUnramifiedFunctionFieldInversion_involutive` removes the double
  inversion.
- `unitaryValue_mul_roundTrip`: let `Ps` be opposite scalar data for `X`
  changed to `ψ`, with reciprocal scalar regular on the unitary characters.
  Let `p₂` and `p₁` be continuations on the smooth contragredient of the
  compact integrals from `P(ψ)` to `P(ψ')` and back, both regular at the
  trivial character. Then there are a compact vector `u` of the compact
  picture of `P(ψ)` for the contragredient and a functional `ℓ` with
  `ℓ u = 1` such that the value at `1` of the reciprocal canonical scalar
  times the coefficient `ℓ (p₁(1) (p₂(1) u))` of the round trip
  `P(ψ) → P(ψ') → P(ψ)` equals `1`. The proof takes the invariant form
  from square integrability (`squareIntegrableCentralSubgroupForm`). It takes
  full-domain continuations of the pair on `X` from unitarizability
  (`ActualCommonLeviV3.continuedPairOfUnitarizable` and the full-domain
  continuation of `ActualOppositeFullDomainContinuationProof`). It takes `φ`,
  `φ'` with nonzero pairing from `exists_compactPictureDualPairing_ne_zero`
  and sets `c = ⟨φ, φ'⟩⁻¹`, `u = φ'`, `ℓ = c ⟨φ, ·⟩`. It then combines
  `scalar_eq_transport_inversion`, `scalar_ne_zero` and
  `unitaryValue_inv_transport_composite_mul`.

The module raises the heartbeat limit to 3200000 for its elaboration.
`scalar_ne_zero_of_pullback` is stated for an arbitrary isomorphism `e`
rather than the concrete Levi change, because the concrete instance makes the
kernel check of the positivity application too slow.
