# Kottwitz signs at regular centralizers

`CommutativeCentralizerSignStatement` first states that the Kottwitz sign
of an inner form of a commutative quasi-split group is one. The adjoint
group of a torus is trivial, so an inner form has the same split rank.
This is the commutative case of the split-rank description of the sign
in Kottwitz, *Sign changes in harmonic analysis on reductive groups*,
Trans. Amer. Math. Soc. 278 (1983), pp. 289–290 and 296–297.

At a regular base element the ordinary geometric centralizer is a torus.
The twisted geometric centralizer of a point with that norm is also a
torus. The quasi-split group and inner forms in `StableOrbitalMatchingAt`
therefore give unit weights. The two identities in the statement express
the signed sums as the sums with all weights one, using the same ordinary
and twisted classes and the same orbital quotient measures. In the
matching identity the ambient Haar measures assign mass one to the
chart level and the extension level, respectively. The orbital quotient
measures are compatible with the supplied centralizer Haar measures.
The sign identities hold for every such choice of measures.

For a regular rational triple with matching away components, the ordinary
centralizers of those components are tori by geometric conjugacy.
`FiniteCentralizerSignData.sign` is therefore one at every away place.
The real sign for a regular element is given separately by
`KottwitzReal.compactFormSign_eq_one_of_isRegularSemisimple` and
`KottwitzReal.centralizerSign_eq_one_of_isRegularSemisimple`.
In the regular form of `HarrisKottwitzPointCountStatement` the sign
clause of `TripleOrbitalData` is thus unnecessary. The triple matching
conditions used here are those of Kottwitz, Invent. Math. 108 (1992),
(5.1), pp. 661–662.
