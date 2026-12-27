# Testing a weak Weyl integral by an algebraic functional

The Weyl integral in the nonarchimedean model of AGIKMS v3 §1.7 is
represented weakly against smooth dual vectors. In a Jacquet integral
one needs to apply a Levi functional which may have no open stabilizer.
This module derives a scalar formula in that situation.

Fix an input section \(f\) and an evaluation point \(g\). Let \(O\)
fix \(f\) under right translation. Choose a compact open subgroup
\(N\) of the source Levi so small that for \(m\in N\),
\(g^{-1}wmw^{-1}g\in O\) and the target half modulus on \(wmw^{-1}\)
is one. Such a subgroup exists by continuity, the open kernel of the
half modulus and local compactness of the source Levi.

Equivariance of any intertwiner \(J\) carries the right invariance to
\(Jf\). Parabolic covariance at \(g\) now shows that \((Jf)(g)\) is
fixed by \(N\) in the source Levi representation. `smoothRead` averages
the algebraic functional over \(N\) using `dualAverage`. For a smooth
inducing representation the average belongs to its smooth dual and
agrees with the original functional on these vectors.

`integral_scalarRead` applies the defining weak integral to the average.
The scalar integrand uses a representative of each left coset. The
descent in `Lift.Realizes` identifies it pointwise with the smooth
test of the descended integrand, giving integrability without a
measurability assumption on the choice of representatives. Its integral
is the original algebraic functional evaluated on \((Jf)(g)\).
The averaging takes place before integration and is essential to this
argument.
