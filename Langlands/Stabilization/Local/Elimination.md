# Elimination of restrictions on the elliptic pairing

`Elimination.Statement` gives a conditional p-adic version of the
corollary of Mœglin–Waldspurger II, X.3.4, pp. 1162–1163, parts (i)
and (ii) and the first symmetry remark. Its inputs include the comparison
of the geometric expression of X.3.2, p. 1154 with a finite restriction
of X.3.3, p. 1161, formula (1).

Work over a nonarchimedean local field of characteristic zero. Fix a
source space, a triplet \(t\), an `EllipticPairing.Family` \(S\), a
label map \(q\) on the rational points with values in a topological
space and a `WeightedPadic.TraceOrbits` system \(D\) in additive height
coordinates. Write \(P(f,g)\) for `S.left f g + S.right f g`. This uses
the two conjugate-linear first-variable terms, the class measures and
the signed inverse Weyl orders of `EllipticPairing`. Relative cuspidality
uses the listed Levis which do not contain a conjugate of the
distinguished Levi, with containment as in `Piece.above`.

For each test \(g\) with relatively cuspidal class, `comparison`
requires a finite selection \(B\) of proper inducing families and
translates, and a matrix \(a\) on the pairs \(x=(i,j)\) of a selected
family and a translate. With
\[
 V_x(f,s)=T_i f(s_{ij}+D_i.\mathrm{pull}(s)),
\]
where \(T_i\) is the virtual induced trace of `TwistInterpolation`, the
required identity for every test \(f\) is
\[
 P([f],[g]) =
 \int_{i\mathcal A_{\tilde G,F}^{*}}
 \sum_{x,y}a_{xy}\,\overline{V_x(f,s)} V_y(g,s)\,d\sigma(s).
\]
The measure is additive Haar probability. The matrix is in the trace
coordinates of \(D\), with their origin phases. This hypothesis allows
the selection and coefficients to depend on the second test and requires
only the displayed finite expression. Establishing it from the spectral
formula, including the reduction to proper Levis, is separate.

The ambient character must be unitary and trivial on the fixed center
(`AdmissibleCharacter`). The selection must satisfy the compatibility
and full-torus orbital expansion assumptions of `TwistInterpolation`.
For each listed Levi \(L\) excluded by relative cuspidality, `outside`
requires its unitary character to be trivial on the fixed center, and
each tempered twisted trace on the normalized constant term \(f_L\)
to be a finite linear combination of the traces \(T_j f(\nu)\) with
\(j\) outside the selection. The coefficients are independent of \(f\).
The representative of \(f_L\) uses `chart.constant` with the ambient
character. These are explicit induction and trace hypotheses for the
argument on p. 1162.

Assume `WeightedPadic.TemperedTraceStatement`, `TorusSeparation.Statement`
and `TwistInterpolation.Statement`. At any fixed relatively cuspidal
second class \(g\), every first class can be replaced without changing
\(P\) by a relatively cuspidal class in `Twisted.tests t q`. Thus
vanishing for all first classes is equivalent both to vanishing for
all relatively cuspidal first classes and to vanishing for all `small`
first classes. A small class is relatively cuspidal and is a sum of a
class vanishing near the exceptional labels and a cuspidal class. Finally
vanishing on pairs of small classes implies vanishing for every pair
whose second class is relatively cuspidal. This last implication is
`Family.extension`.
