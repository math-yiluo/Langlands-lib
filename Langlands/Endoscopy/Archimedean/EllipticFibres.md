# Elliptic representatives with the same inducing pair

`EllipticFibresStatement` is a finiteness consequence of the description
of lifted elliptic triples in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, IV.1.2, p. 429. It concerns the
discrete labels underlying the twists of the elliptic coordinates used
in IV.3.4, p. 461.

Consider a linear real reductive group \(G\), a parabolic pair \(P_0\),
a twisted space for \(G\), and a unitary character \(\omega\). Use an
`EllipticSection` of the normalized lifts, with one representative up to
conjugacy and phase. Fix a normalized elliptic lift \(p\), with inducing
subgroup \(M\) and representation \(\sigma\).

`NormalizerLift.SameInducing` compares pairs by conjugacy of the
subgroups in \(G\) and unitary equivalence of the transported actions.
It forgets the twisted normalizing point and the chosen operator.
The representation here is on the full inducing subgroup, including its
split character.

The subset of section indices having the same inducing pair as \(p\)
admits an injection into the ordinary Weyl stabilizer of \(\sigma\)
in \(N_G(M)/M\). That stabilizer is finite by the `FullCommutant`
condition in ellipticity. In particular the subset of indices is finite.

The injection depends on choices of conjugating elements. Transporting
the normalizing points back to \(M\) and comparing with the point of
\(p\) gives Weyl elements. Equality of the resulting cosets gives a
Levi translation of the points. Schur's lemma then accounts for the
phase ambiguity of the operators.
