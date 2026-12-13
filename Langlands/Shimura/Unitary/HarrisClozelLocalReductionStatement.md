# The two local inputs to the finite-place test pair

`Langlands.Shimura.ClozelPadicPlace.HarrisClozelLocalReductionStatement` is the implication
\[
\texttt{HarrisClozelLocalTraceStatement} \to
\texttt{HarrisClozelLocalAssociationStatement} \to
\texttt{HarrisClozelTwistedTraceNonvanishing}.
\]
All three propositions use the quasi-split model of
`HarrisClozelPadicNonvanishing` over quadratic extensions of nonarchimedean
local fields of characteristic zero, in every rank. Regularity of \(\delta\)
means separability of the characteristic polynomial of \(\delta\theta(\delta)\),
where \(\theta\) is the conjugate inverse-transpose twist defined by the antidiagonal form.

The first premise supplies a regular point where arbitrarily small regular-supported
tests detect the given irreducible admissible representation with its prescribed
intertwiner and group Haar measure. The second supplies a neighbourhood of each
regular point where every supported test has an associated unitary test for the
two prescribed Haar measures. The conclusion asks for one such associated pair
with regular support on the general linear side and nonzero twisted trace.

The implication isolates the choice after (4.21) in the proof of Proposition 4.11,
printed pp. 129–130 of L. Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991),
`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
The association premise incorporates the represented-norm issue in applying
Lemme 4.10 (printed p. 128) to the quasi-split group. `IsAssociated` uses the
stable orbital integral identity of (4.15)(i) (printed p. 125).
