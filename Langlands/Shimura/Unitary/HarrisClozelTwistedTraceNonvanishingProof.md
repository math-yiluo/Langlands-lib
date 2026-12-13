# Nonvanishing of the twisted trace with an associated unitary test

`Langlands.Shimura.ClozelPadicPlace.harrisClozelTwistedTraceNonvanishing` proves
`HarrisClozelTwistedTraceNonvanishing` from `HarrisClozelPadicNonvanishing`.
For the prescribed Haar measures, an irreducible admissible representation of
\(\mathrm{GL}_n(E)\) and the given intertwining isomorphism admit a test \(\varphi\)
with nonzero twisted trace and support in the twisted regular set, together with
an associated test \(f\) on the quasi-split unitary group.

The proof applies `harrisClozelLocalReduction` to `harrisClozelLocalTrace` and
`harrisClozelLocalAssociation`. The first input supplies a point \(\delta\) with
regular semisimple twisted norm at which every open neighbourhood admits a
suitable trace test. The second input gives one such neighbourhood on which
**every** test supported there has an associate for the two prescribed measures.
The reduction chooses \(\varphi\) in that neighbourhood and obtains \(f\) for this
same \(\varphi\), preserving the nonzero trace. Realization of the norm in the
unitary group is included in the proof of local association.

This is the local choice in the proof of Proposition 4.11, printed p. 130 of
L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145. See Lemme 4.10 on
p. 128 for the neighbourhood argument and (4.15)(i) on p. 125 for association.
