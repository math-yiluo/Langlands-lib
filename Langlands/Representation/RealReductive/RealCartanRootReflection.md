# Real root reflection representative

For a normalized real root triple \((H,E,F)\),
`reflectionRepresentative` is \(w=\exp(\pi(E-F)/2)\) in the maximal compact
subgroup. Its adjoint action on the original Cartan is \(X\mapsto X-\alpha(X)H\).
In the complexification, the adjoint derivative of \(\pi(E-F)/2\) has
eigenvalue \(\pi i\) on \(H+i(E+F)\), so the exponential sends \(H\) to
\(-H\). The derivative vanishes on the kernel of \(\alpha\), giving the
reflection on the whole Cartan.

`corootSign` is \(w^2=\exp(\pi(E-F))\). On a normalized inverse Cayley
plane with compact direction \((E-F)/2\), this exponential is the value of
the corresponding complex coroot at \(-1\).

For \(z\) in the maximal compact subgroup, conjugation by \(w\) fixes \(z\)
if \(\operatorname{Ad}(z)E=E\), and gives \(w^2z\) if
\(\operatorname{Ad}(z)E=-E\). In the second case the dagger involution forces
\(\operatorname{Ad}(z)(E-F)=-(E-F)\), so \(zwz^{-1}=w^{-1}\).
It follows that a character on a subgroup containing \(z\) and \(w^2\)
changes sign at \(z\) under this conjugation if its value on \(w^2\) is
\(-1\).

The conjugation and character computations are the real \(SL_2\)
calculation in Knapp and Zuckerman, *Classification of irreducible tempered
representations of semisimple groups*, Part I, Annals of Mathematics 116
(1982), §4, equations (4.11)–(4.15), pp. 413–414.
