# Equivariance of the restriction to the point \((0,\infty')\)

In the proof of Laumon 1987, (2.5.5), printed p. 168, the
identification of the generic monodromy at \(\infty'\) of the transform
of \(j_!F[1]\) with \(\mathcal F^{(0,\infty')}_\psi(F|_{\eta_0})\)
respects the arithmetic Galois actions. This module proves the two
facts this needs. First, the action on the stalk at \((0,\infty')\) of
the global vanishing cycles does not depend on the equivariant system
used to define it. Second, the stationary phase (2.3.3.1)(iii), p. 161,
makes the restriction from the nearby stalk at \(\infty'\) to that stalk
equivariant.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Declarations

Throughout, \(k\) is a finite field, \(\ell\) a prime different from its
characteristic, \(\psi\) an additive character, \(K\) a bounded
constructible complex on \(A\) and \(\sigma\) an element of the
arithmetic Galois group `Gal(endGenericClosure k/endField k)`.

- `comp_comp_eq_of_comm`: two commuting squares
  \(a f = f b\) and \(b d = d c\), and \(c = c'\), give
  \(a (f d) = (f d) c'\).
- `fieldMonodromyShiftEquiv K`: the field monodromy of
  \((\mathcal H^0(K[-1]))|_{\eta_\infty}\) is equivalent to that of
  \((\mathcal H^{-1}K)|_{\eta_\infty}\). It is the image under
  `fieldMonodromyFunctor` of `infinityEndLisseSheafShiftIso`.
- `localFourierGlobalStalkAction_zeroInfinity_eq`: let `S` and `S'` be
  equivariant systems of vanishing-cycles maps on the global chart at
  \(\infty'\) (`VanishingCyclesMaps.IsEquivariant`). Suppose the
  nearby-to-vanishing map `mor₂` of the specialization triangle of the
  chart kernel `infiniteFourierChartKernel ℓ ψ K` is an isomorphism, as
  the first clause of `IsInfiniteFourierStationaryPhase` provides. Then
  `S` and `S'` give the same action `localFourierGlobalStalkAction` on
  the stalk at \((0,\infty')\). This follows from
  `VanishingCyclesMaps.map_act_eq_of_isEquivariant` and
  `pointStalkAction_congr` of `LocalFourierStalkCanonicity`. The isomorphism
  needed by the former is the pullback of `mor₂` to the point along the
  Galois translate of the special fibre.
- `localFourierGlobalStalkAction_zeroInfinity_eq_transport`: on the chart
  of the stationary phase, the action at the image of \((0,\infty')\) is
  the transport `pointStalkTransport` of that point to itself, by
  `pointStalkTransport_self`. The point is fixed by \(\sigma\)
  (`rationalStrictChartPoint_galois`), because it comes from a rational
  point.
- `pointComplexMap_comp_localFourierGlobalStalkAction_zeroInfinity`: let
  `S₀` satisfy `IsInfiniteFourierStationaryPhase` for \(K\), and let
  `S₁` be a system on the global chart whose action at \((0,\infty')\)
  agrees with that of `S₀`. Then `pointComplexMap` of the restriction
  `infiniteFourierStalkRestriction` to \((0,\infty')\) intertwines the
  nearby-cycles action `rationalPointStalkAction` at \(\bar s\) with the
  action of `S₁`. The proof rewrites the action of `S₁` as the transport
  above. It then applies the equivariance clause of the stationary phase
  to the point \((0,\infty')\) and its translate by \(\sigma\), which is
  the same point.
- `homology_restriction_zeroInfinity_comm`: the same equivariance after
  the degree \(-1\) homology functor.

## Implementation notes

The global chart `LocalFourierPhase.globalChart k .zeroInfinity` and the
chart of the stationary phase,
`fourierTraitProjection (infiniteFourierProjection k)
(infiniteFourierTargetTrait k)`, are equal by definition. The same holds
for the global vanishing cycles and `infiniteFourierChartVanishingCycles`.
Lean checks these equalities by unfolding both sides, which is costly.
The proofs therefore combine equalities with `Eq.trans` and `congrArg`
in term mode rather than rewriting, and the last two declarations raise
the heartbeat limit to 400000.
