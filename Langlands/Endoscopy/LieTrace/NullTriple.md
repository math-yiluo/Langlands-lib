# Rational triples for nonzero null directions

The treatment of directions at infinity in Waldspurger, *Une formule des
traces locale pour les algèbres de Lie p-adiques*, IV.3–IV.4, pp. 55–58,
uses the structure of nilpotent elements. The following derived statement
connects the criterion in `OrbitalEscape` to rational nilpotent geometry.

Let \(G\) be a connected reductive group over a nonarchimedean local field
\(F\) of characteristic zero. Suppose \(z\ne0\) in its Lie algebra satisfies
\(p(z)=p(0)\) for every continuous \(F\)-valued invariant of the rational
adjoint action. `NullTripleStatement` asserts that there are Lie algebra
elements \(h,f\) over \(F\) with \(h\ne0\) and
\[
 [z,f]=h,\qquad [h,z]=2z,\qquad [h,f]=-2f.
\]
The passage uses the central projection and the adjoint characteristic
polynomial to reach the hypotheses of the Jacobson–Morozov theorem on
the derived algebra. No assertion about integration of the triple to a
homomorphism of algebraic groups is made.
