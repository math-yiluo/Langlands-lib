# Integrating the infinitesimal Whittaker equations

For a generic cell, `JacquetGradingIntegration` asks for one
`JacquetGrading` that works for every unitary inducing representation
\(\sigma\) of the zero Levi and every exponent \(x\). Write \(\pi\) for
the normalized smooth induction. Suppose a complex linear functional
\(J\) is continuous for the smooth induction topology and satisfies
\[
 J(d\pi(X_i)F)=\psi(X_i)J(F)
\]
for each generator of the grading and every section \(F\). Then
\(J(\pi(u)F)=\chi(u)J(F)\) for every \(u\) in the character subgroup.
The functional may vanish.

This is a derived step linking the equations in `JacquetMomentSpaces`
to the group identity in `JacquetDensityRigidity`. The spanning and
exponential identities of `JacquetGradingExistence` allow one to pass
from the finite list of equations to the transported nilradical. The
scalar differential equation along each one-parameter subgroup then
recovers its character. Continuity on smooth sections allows
differentiation after applying the functional.
