# Points of the global Harris moduli scheme

The module `HarrisGlobalModuliScheme` builds the global moduli scheme
`GlobalModuli.scheme` over the ring \(\mathcal O_{K,T_0}\) of \(T_0\)-integers.
It is the open and closed lift locus `liftLocus` in the compatible action scheme
\(Z\) (`actionScheme`) over an `AffineFineModuli` \(M\). Here \(M\) is a fine
moduli scheme of polarized abelian schemes of dimension \(g\) with full level
\(\ell_0^k\) structure, and \(a_M\) is its universal datum. This module
describes the maps from a locally Noetherian scheme to the global moduli scheme
as data on that scheme: a point of \(M\) together with an action of the Harris
order \(\mathfrak O\) on the pulled-back datum, satisfying explicit conditions.
It also proves that these conditions are invariant under polarized
isomorphisms that intertwine the actions.

## General lemmas

- `Langlands.AlgebraicGeometry.isUnit_natCast_of_over`: if a natural number
  \(m\) is a unit in \(R\), it is a unit in \(\Gamma(Y,\mathcal O_Y)\) for every
  scheme \(Y\) over \(\operatorname{Spec}R\). The proof maps the unit through
  \(R\cong\Gamma(\operatorname{Spec}R,\mathcal O)\to\Gamma(Y,\mathcal O_Y)\).
- `Langlands.AlgebraicGeometry.subset_coe_finset_inf_clopens`: a set lies in a
  finite infimum of clopen sets exactly when it lies in each of them (induction
  on the finite set).
- For a morphism \(z\colon T'\to T\) of schemes over \(S\), let \(c\) be the
  canonical isomorphism `relativeBaseChangeComparisonIso` from the direct
  pullback of an abelian scheme to \(T'\) to its pullback to \(T\) and then
  along \(z\).
  `mapTuple_relativeBaseChangeComparisonIso` says that \(c\) carries the direct
  pullback of a tuple of torsion sections to the successive pullback.
  `DualWitness.pullbackMap_relativeBaseChangeComparisonIso` says the same for a
  polarization: the direct pullback equals \(c\), then the successive pullback,
  then the dual of \(c\). Both reduce, after writing \(z\) as `Over.homMk`, to
  the Library's `pullbackTuple_comp` and `DualWitness.pullbackMap_comp`, through
  `relativeBaseChangeComparisonIso_homMk`.
- `Datum.relativePullbackIso` combines the two into a `PolarizedIso` from the
  direct pullback of a Mumford datum to \(T'\) to its successive pullback.

## The conditions of the moduli problem

Fix a prime \(\ell_0\), an exponent \(k\), the finite Weil transition input
`compatibility`, a lattice `Lat` in \(A\), a finite set \(T'\) of primes and
vectors \(b_1,\dots,b_{2g}\in A\). Let \(X\) be a polarized datum of full level
\(\ell_0^k\) over a quasi-separated scheme \(S\), with an action
\(\alpha\colon\mathfrak O\to\operatorname{End}(X)\). Let \(i_\alpha\) be the
\(\mathbb Q\)-algebra homomorphism from \(A\) to the rational endomorphisms
that extends \(\alpha\) (`harrisHodgePELRationalAction`).

- `GlobalFrameCondition` is the lift condition. At every geometric point of
  \(S\) and every \(\ell\in T'\) there is an \(\ell\)-adic Weil frame for
  \((X,i_\alpha)\) and the Hermitian form `harrisHodgePELForm` that is integral
  for `Lat` (`HasIntegralPrimeFrame`). At every geometric point there is also
  an \(\ell_0\)-adic frame that is integral for `Lat` and, modulo \(\ell_0^k\),
  sends \(b_1,\dots,b_{2g}\) to the level sections of \(X\)
  (`HasIntegralPrimeFrameReducingTo`).
- `GlobalModuliCondition`, for \(S\) over \(\mathcal O_{K,T_0}\), is
  `GlobalCompatibleAction` (compatibility of \(\alpha\) with the involution and
  the polarization, and the Lie determinant condition for \(f\)) together with
  `GlobalFrameCondition`.
- `globalFrameCondition_iso` and `globalModuliCondition_iso`: let
  \(e\colon X'\cong X\) be a `PolarizedIso` with
  \(\alpha'(x)\,e=e\,\alpha(x)\) for all \(x\in\mathfrak O\). Then each
  condition holds for \((X',\alpha')\) exactly when it holds for
  \((X,\alpha)\). By the Library's `integralActionRationalExtension_intertwines`,
  \(e\) also intertwines the rational actions. The frame statements then follow
  from `hasIntegralPrimeFrame_iso_iff` and
  `hasIntegralPrimeFrameReducingTo_iso_iff` (module `PrimeWeilFrameIso`), and
  the compatibility statement from `globalCompatibleAction_iso`.

## Points

Assume that \(\ell_0\) and every prime of \(T'\) are units in
\(\mathcal O_{K,T_0}\) (hypotheses `hℓ₀` and `hT'`).

- `GlobalModuli.range_subset_liftLocus_iff`: a morphism \(y\colon Y\to Z\) from
  a quasi-separated scheme lands in `liftLocus` exactly when the pullback along
  \(y\) of `actionDatum`, with the pullback of `universalAction`, satisfies
  `GlobalFrameCondition`. This combines the Library's
  `range_subset_primeFrameLiftLocus_iff` and
  `range_subset_primeFrameReducingLiftLocus_iff` with
  `harrisHodgePELRationalAction_baseChange`.
- `GlobalModuli.projection` is the map from the global moduli scheme to \(M\)
  over \(\mathcal O_{K,T_0}\). For a map \(x\colon T\to M\), `pointTest`
  regards \(T\) as a locally Noetherian test scheme over \(M\).
- `GlobalModuli.globalRelativeActionLocusHomEquiv_pointTest`: let \(z\) be a map
  over \(M\) from \(T\) to \(Z\). The action that
  `globalRelativeActionLocusHomEquiv` attaches to \(z\) is the restriction
  (`relativeEndRestrict`) of `universalAction` along \(z\). This is
  `globalRelativeActionLocusHomEquiv_comp` applied to \(z\) followed by the
  identity of \(Z\).
- `GlobalModuli.range_subset_liftLocus_iff_pointTest`: the map \(z\) lands in
  `liftLocus` exactly when its attached action on \(x^*a_M\) satisfies
  `GlobalFrameCondition`. The proof transports the previous criterion along
  `Datum.relativePullbackIso` with `globalFrameCondition_iso`. The intertwining
  comes from `relativeEndRestrict_comparison_intertwines`.
- `GlobalModuli.liftEquiv`: maps \(\varphi\) to the global moduli scheme with
  \(\varphi\circ\)`projection` \(=x\) correspond to maps \(z\) over \(M\) from
  \(T\) to \(Z\) landing in `liftLocus`. Composition with the open immersion
  is inverse to the lift along it (`IsOpenImmersion.lift`).
- `GlobalModuli.fiberEquiv`: for a locally Noetherian \(T\) over
  \(\mathcal O_{K,T_0}\), these lifts of \(x\) correspond to actions \(\alpha\)
  of \(\mathfrak O\) on the abelian scheme of \(x^*a_M\) with
  `GlobalModuliCondition` for the structure map of \(T\). This is `liftEquiv`,
  then `globalRelativeActionLocusHomEquiv` restricted by
  `range_subset_liftLocus_iff_pointTest`. `fiberEquiv_apply_coe` identifies the
  action as the restriction of `universalAction` along the map to \(Z\).
- `GlobalModuli.homEquiv`: for a locally Noetherian \(T\) over
  \(\mathcal O_{K,T_0}\), maps from \(T\) to the global moduli scheme over
  \(\mathcal O_{K,T_0}\) correspond to pairs \((x,\alpha)\). Here \(x\) is a
  map from \(T\) to \(M\) over \(\mathcal O_{K,T_0}\), and \(\alpha\) is an
  action of \(\mathfrak O\) on the abelian scheme of \(x^*a_M\) satisfying
  `GlobalModuliCondition`. It is the decomposition of the maps into the fibres
  of composition with `projection` (`Equiv.sigmaFiberEquiv`), followed by
  `fiberEquiv` on each fibre. `homEquiv_fst` says that the first component is
  \(\varphi\circ\)`projection`. `homEquiv_snd` says that the action is the
  restriction of `universalAction` along the map to \(Z\) underlying
  \(\varphi\).

This module describes the points of the global moduli scheme for each test
scheme separately. It proves no compatibility of `homEquiv` with pullback along
maps of test schemes. It does not compare these points with the integral Harris
moduli functor.

## Source

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §5, printed pp. 390–392. Kottwitz defines the moduli problem by
isomorphism classes of polarized abelian schemes with an action of the order
and level structure. He represents it relatively over Mumford's moduli space of
polarized abelian schemes with level structure. Here the
moduli conditions are those of `GlobalModuliCondition`, whose level part is
expressed through integral prime-adic Weil frames at the primes of \(T'\) and
at \(\ell_0\). This formulation is derived and does not appear in the source.
The description of points follows the construction of the scheme in the module
`HarrisGlobalModuliScheme`.
