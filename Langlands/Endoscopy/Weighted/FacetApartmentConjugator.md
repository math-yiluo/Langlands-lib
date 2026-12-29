# Moving the distinguished split torus into a chart apartment

Let \(C\) be a chart and let \(j:S\to G\) be the distinguished split torus
in a `KPBuildingDatum` for its group \(G\). To use one translation of the
apartment for both the normalizer action and the cocharacter calculations,
`Chart.IsApartmentConjugator` records two properties of \(d\in G(F)\).

* The `normalizes` field says \(dnd^{-1}\) satisfies `C.NormalizesSplitTorus`
  for every \(n\in\mathrm{normalizerPoints}(j)\).
* The `inApartment` field says that for every cocharacter \(\nu\) of \(S\), the cocharacter
  \(\operatorname{Int}(d)\circ j\circ\nu\) satisfies `C.InApartment`
  for some integral linear form on the chart character lattice.

When `C.MaxApartment` holds, `Chart.exists_apartment_conjugator` proves
the existence of such a \(d\) by rational conjugacy of maximal split tori
and restriction of chart characters.

## Proof

Choose the maximal split torus \(a:T\to G\) supplied by `MaxApartment`.
The first conclusion of `GroupScheme.maximalSplitTorusConjugacy`
gives a rational point \(d\) and an isomorphism \(e:S\to T\) such that
\(\operatorname{Int}(d)\circ j=a\circ e\).

On rational points every \(a(t)\) equals \(d j(s)d^{-1}\) with
\(s=e^{-1}(t)\). Conjugating by \(dnd^{-1}\) gives
\(d(n j(s)n^{-1})d^{-1}\). By `normalizerPoints_conj_map` the middle
factor belongs to \(j(S(F))\), so the result belongs to \(a(T(F))\).
Applying the same calculation to \(n^{-1}\) gives the reverse implication
in the subgroup normalizer criterion. The torus \(a\) and its given
geometric containment in the chart thus witness `NormalizesSplitTorus`.

For the second conclusion, write the conjugated cocharacter as
\(a\circ(e\circ\nu)\). Apply `Chart.inApartment_restrict` to
\(e\circ\nu\) on \(T\). The resulting form pairs each restricted
chart character with that cocharacter.
