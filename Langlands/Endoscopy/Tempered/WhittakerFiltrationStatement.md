# Compact Whittaker types from a filtration

`Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement` gives a criterion
for `WhittakerLattices`, used to extract an ordinary regular coefficient in
the argument of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.4, pp. 188–189. It is derived
from the construction for regular nilpotent elements in S. Varma, *On a
result of Moeglin and Waldspurger in residual characteristic 2*, especially
Lemma 5(a), Lemma 6, Remark 3 and the proof of Lemma 9(a), PDF pp. 8, 10,
12 and 20. Here the positive factor is written first. A subgroup
factorization in the opposite order gives this order by inversion.

Fix closed subgroups \(U,P\) of \(G\), a locally constant character
\(\chi\) of \(U\), and open subgroups \(K_n\). At sufficiently large
levels the positive factors \(K_n\cap U\) grow and the opposite factors
\(K_n\cap P\) shrink. Every element of \(U\) eventually belongs to
\(K_n\), and \(K_n\cap P\) eventually lies in every given open subgroup.

The Lie data are a chart \(e\), an open compact lattice \(L\), scalars
\(t_n\to0\) with \(t_n\ne0\), a nondegenerate symmetric form \(\beta\)
and a unitary additive character \(\psi\). Write \(L_n=t_n L\).
The hypothesis `OrbitPatch` fixes the orbital distribution, measures
and the patches in \(x+t_n L^\perp\), where \(x\) is the specified
orbit representative. At large levels assume the volumes of \(K_n\)
and \(L_n\) agree for the given measures.

`WhittakerCoordinates` describes one level. The group \(K_n\) is compact,
is the conjugate of \(e(L_n)\) by \(a\), and factors as
\((K_n\cap U)(K_n\cap P)\). The character `inversePhase` is
\(\alpha(y)=\psi(\beta(-t_n^{-2}x,y))\), valued in complex units.
For \(y\in L_n\cap(2L_n+Z)\) the hypothesis compares \(\alpha(y)\)
with \(\chi(u)^{-1}\) whenever \(a e(y)a^{-1}=up\) in those factors.
The remaining hypotheses give a compact set of logarithms \(M\)
containing halves of elements of \(L_n\), inversion in the chart, and
a skew biadditive bracket \(b\). The annihilator of \(L_n\) under
\(\alpha\circ b\) is \(L_n+Z\). Conjugation by \(e(m)\) for \(m\in M\)
acts in coordinates by \(y\mapsto b(m,y)+y\) modulo a subgroup \(J\)
killed by \(\alpha\). The commutator has logarithm in
\(L_n\cap(2L_n+Z)\) congruent to \(b(m,y)\) modulo \(J\).

Finally, the positive factor at the next level has conjugated logarithms
in \(M\) fixed by an additive map preserving \(L_n\) and killing \(Z\).
Under these assumptions `WhittakerLattices` holds. In particular the
compact characters, normalized tests, approximation, stability and
conjugation phases can be obtained from this data. The criterion assumes
the chart estimates and orbit geometry for the given group.
