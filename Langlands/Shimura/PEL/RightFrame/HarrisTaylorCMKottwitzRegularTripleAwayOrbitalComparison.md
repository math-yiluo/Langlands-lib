# Prime-to-\(p\) orbital integrals of count triples and rational lifts

`RegularTripleAwayOrbitalComparisonStatement` compares the ordinary orbital
integral at a regular count triple's away entry with the integral at a conjugate
away component of a rational point. The ambient Haar measure is common to both
integrals. Each centralizer measure is transported from the same rational
reference. The count normalization gives the pushforward to the finite
centralizer's away factor, while the geometric normalization gives the
pushforward directly to the centralizer of the rational lift's away component.

The proof of `regularTripleAwayOrbitalComparison` composes the count pushforward
with the triple's `awayEquiv`. The normalization `finite_away` identifies the
result with the count orbital centralizer measure. The pointwise identity
`regularTriple_awayEquiv_eq_conj` shows that ordinary conjugation carries this
measure to the geometric orbital centralizer measure. The quotient transport
in `isCompatible_map_twistedConj` applies with the identity twist. Uniqueness
of compatible quotient measures identifies the transported quotient with the
geometric quotient, and `twistedOrbitalIntegral_map_conj` gives the integral
equality for every test function.

This is the away orbital factor in the comparison of the point count with the
geometric trace formula. Kottwitz's *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. 5 (1992), equations (19.2)–(19.5), uses the
prime-to-\(p\) orbital integral in the count. The lemma derives its transport
from the specified Haar measures and the quotient integral formula.
