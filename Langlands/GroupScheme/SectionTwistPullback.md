# Pullback of the twist at a prescribed parameter

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31, uses
an action of the classifying stack of the regular centralizer. This statement
isolates the comparison along a map of test schemes over the parameter space.

Let \(J\) be the commutative stabilizer of the section and let the map from
\(\chi^*J\) to the universal stabilizer be equivariant for conjugation.
For \(g:X\to Y\) over \(C\), a quotient object \(A\) with parameter \(Y\to C\)
restricts to one with parameter \(X\to C\). Suppose \(D\) presents a twist of
\(A\) by a \(J_Y\)-torsor \(Q\), and \(E\) presents a twist of the restricted
inputs. Then there is a unique arrow from the output of \(E\) to the
restriction of the output of \(D\) carrying the product map of \(E\) to the
pullback of that of \(D\), with the canonical product comparison understood.
This is an isomorphism since the target category is a groupoid.

`SectionTwistPullbackStatement` assumes both presentations. The comparison
applies to arbitrary base change, including over singular orbits.
