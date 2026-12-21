# Rational nilpotent orbits for quasi-split unitary groups

Let \(F\) be a characteristic-zero nonarchimedean local field, let
\(a\in F^\times\) be a nonsquare, and put \(K=F(\sqrt a)\). Write
\(J\) for the signed antidiagonal matrix of size \(n\) and \(X^*\)
for conjugate transpose over \(K/F\).

`UnitaryNilFiniteStatement` asserts that the action by conjugation of
\[
   \{g\in\mathrm{GL}_n(K)\mid g^*Jg=J\}
\]
has only finitely many orbits of nilpotent matrices in
\(\{X\in M_n(K)\mid X^*J+JX=0\}\). Here \(n\) is any natural number.
The action is `Generic.unitaryAdjoint` on `UnitaryRegular.lieSpace`.

This is the unitary instance of the finiteness needed to index nilpotent
orbital distributions in the local character expansion at one used in
AGIKMS, Appendix D.4, pp. 188–189. The assertion is derived from the
matrix model and finiteness of square classes over \(F\).
