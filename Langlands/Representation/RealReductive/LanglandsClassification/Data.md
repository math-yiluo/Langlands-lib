# Langlands data and quotients

For a parabolic pair \(P\) of a linear `RealReductiveGroup`, `IsLanglandsData`
requires an irreducible Hilbert representation \(\sigma\) of the zero Levi \(M\)
and a complex exponent \(\nu\) with real part in the open positive chamber.
The temperedness condition `IsTempered P.zeroLevi σ μ` uses a Borel Haar
measure \(\mu\) on the zero group of \(M\). For every positive restricted root
\(\alpha\), the chamber condition means
\(\operatorname{Re}\nu(H_\alpha)>0\) at its trace-dual vector \(H_\alpha\).
`IsLanglandsQuotient` requires an irreducible module and a surjective
\((\mathfrak g_{\mathbb C},K)\)-intertwiner onto it from the Harish-Chandra module of
`ParabolicPair.normalizedInduction`.

The inducing conditions follow Knapp, *Representation Theory of Semisimple Groups*
(1986), §VIII.15, printed pp. 266–267. The quotient is formulated on the
Harish-Chandra module as in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups* (2000), IV.3–IV.4,
printed pp. 81–86.

The predicates in `Langlands.RealReductive` concern linear real reductive groups
and their Harish-Chandra modules. The `IsLanglandsQuotient` predicates in the module
`Langlands.Representation.Classification.LanglandsData` concern non-archimedean
smooth representations.
