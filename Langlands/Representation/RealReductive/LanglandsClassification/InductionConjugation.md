# Compact conjugation of normalized induction

`InductionConjugationStatement` says that compact-conjugate parabolic data
give equivalent normalized induced Hilbert representations.
The hypotheses are those of `IsKConjugateLanglandsData`. They identify the
parabolic subgroups, split parts, parameters, and inducing representations by
conjugation by an element \(k\) of the maximal compact subgroup. The inducing
equivalence \(e\) is a continuous complex linear equivalence.

The result follows from the normalized induced picture and its compact norm
in Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VII,
§1, (7.2), pp. 167–169. In the right-covariant function convention, the
transport is \(F \mapsto (x \mapsto e(F(xk)))\).

`inductionConjugation` verifies smoothness by transporting each
one-parameter derivative by \(\operatorname{Ad}(k^{-1})\).
`parabolicConjugation` identifies the nilradical and the exponent \(\rho\),
so the \(MAN\) covariance equation is preserved. Right translation by \(k\)
preserves Haar measure on the maximal compact subgroup, and pointwise
application of \(e\) gives a bounded operator on \(L^2\). The operator sends
restrictions of smooth sections to restrictions of their transported sections
and hence sends their closure to the corresponding closure. The same
construction for \(k^{-1}\) and \(e^{-1}\) gives its inverse.
The two operators commute with left translation on smooth sections by
associativity of multiplication, and continuity extends this identity to
the Hilbert space.
