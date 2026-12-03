# Ind-étaleness of the end chart

`endChartIndEtale` proves `EndChartIndEtaleStatement`. For every field and every
end, the homomorphism \(k[X]\to\texttt{endRing}\,k\) that sends \(X\) to the
uniformizer is ind-étale. The four choices of end have the same homomorphism in
their respective coordinates. This is the étale neighbourhood description of
the henselian trait in Laumon (1987), (2.1.1), printed p. 151.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The proof applies `RingTheory.pair_henselization` to \(k[X]\) and its maximal
ideal \((X)\). The resulting ring is the filtered colimit of the étale
neighbourhoods of that pair. The extended ideal has field quotient and lies
in the Jacobson radical, so the ring is henselian local with this maximal
ideal. The universal property of the pair henselization gives a map to
`endRing k`. The local universal property of `endTraitHenselization` gives a
map in the opposite direction. Both maps are local and their composites
are identities by uniqueness in the two universal properties. Reindexing
the étale neighbourhoods over a small equivalent category and transporting
their colimit by this isomorphism gives the ind-étale presentation.

`weaklyEtale_endTraitToChart` passes to spectra and composes with the
polynomial presentation of the affine chart. The projective statement
`weaklyEtale_endTraitToProjectiveLine` further composes with the appropriate
open immersion.
