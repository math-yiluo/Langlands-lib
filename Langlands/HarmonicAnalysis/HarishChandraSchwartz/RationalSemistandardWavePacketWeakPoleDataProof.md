# Root factors for the regularized weak intertwining terms: proof

This module proves `CommonLeviRegularizedWeakPoleDataStatement` (module
`RationalSemistandardWavePacketWeakPoleData`), Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii),
printed pp. 312–313 (`waldspurger-2003-plancherel`): near each orbit point
there are common root factors for the component density and the
pole-cleared regularized intertwining terms of all Weyl elements, with
continuous shifted factors, a uniform ratio bound and continuous extension to
the regularizing parameter `0`.

`commonLeviRegularizedWeakPoleData` has the statement's variable block and
proves `CommonLeviRegularizedWeakPoleDataStatement C hindex Q hK hPK ρ hi`.

## Proof

The proof uses a single witness factor with exponent `1` and ratio bound `2`.
This witness is itself a product of unitary basis-coordinate root factors
(`ℓ(x) = Q₀((Ψ₀ x)⁻¹)` below, for one product `Q₀` of such roots and the
conjugated parameter `Ψ₀ x` of the reference lift), so the multiplicities
of the individual roots are internal to it; the statement's index `r = 1`
counts witnesses, not roots.

1. The Weyl set `W` is nonempty. Since the Levi of `q` is that of `t`, the
   class of the identity of the normalizer belongs to the equality transporter
   (`mk_mem_semistandardWeylConjugacySet_iff`, with
   `(G.innerIso 1).inv = 𝟙`). Fix `w₀ ∈ W`.

2. `exists_referenceChart` (module
   `RationalSemistandardWavePacketWeakTermLocal`) for the reference lift
   `lift w₀` gives continuous functions `ℓ`, `h` on the unitary characters of
   the Levi of `t`. Every translate `ℓ(s ·)` is nonzero almost everywhere for
   the character Haar measure, the density at the twist by `x` is
   `h(x) ℓ(x)²`, and for each `w ∈ W` the local factor data hold for the
   compact lift `lift w` at every chart point.

3. The twisting map `x ↦ twistAt x` onto the orbit is the composite of the
   quotient map by the stabilizer with the homeomorphism
   `discreteSeriesOrbitHomeomorph`. The stabilizer is finite
   (`SourceMeasure.finite_literalDiscreteSeriesStabilizer`), so the twisting
   map is a surjective local homeomorphism
   (`isLocalHomeomorph_finiteCharacterQuotient`,
   `isOpenQuotientMap_discreteSeriesOrbitMap`). Two characters with the same
   twist differ by an element of the stabilizer (`QuotientGroup.eq`).

4. An open conull set of characters maps onto a set carrying almost every
   orbit point for the component orbit measure
   (`GlobalSynthesis.ae_componentOrbit_of_unitaryOpen`).

5. `W` is finite (`IsConnectedReductive.finite_relativeWeylGroup`), and
   `exists_poleData_of_chart` (module
   `RationalSemistandardWavePacketWeakPoleChart`) applied to these data, with
   `term_w = commonLeviRegularizedWeakIntertwiningTerm C hi (lift w) v m`, gives
   the conclusion of the statement.
