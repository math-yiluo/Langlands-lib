# Exact smoothing on a finite-dimensional range in the lifted compact picture

Let \(D\) be left convolution by a continuous scalar weight on the lifted
maximal compact subgroup, and suppose its range \(F\) is finite-dimensional.
Given a compactly supported continuous test \(b\), write \(b_\psi\) for the
compact average of its left translates by that weight. Let \(T_\nu\) be the
restriction to \(F\) of \(D I_\nu(b)\), where \(I_\nu\) is the integrated
minimal compact action.

The test `coverMinimalSmoothingTest` is the finite sum
\[
h_\nu=\sum_{j=0}^{\dim F-1}
 \frac{-[x^{j+1}]\det(x-T_\nu)}{[x^0]\det(x-T_\nu)}
 \, b_\psi^{*(j+1)}.
\]
Each power is a continuous compactly supported function. The integrated action
of \(b_\psi\) on \(F\) agrees with \(T_\nu\). The convolution composition
identity then gives the action of each positive power by induction. On the
invertible locus the Cayley–Hamilton identity gives \(I_\nu(h_\nu)v=v\) for
every \(v\in F\), as proved by `coverMinimalIntegratedAction_smoothingTest_apply`.

The constant characteristic coefficient cuts out the complement of the
invertible locus. The matrix entries of \(T_\nu\) are entire, so this locus is
open and the coefficients of the powers in \(h_\nu\) are holomorphic there.
If \(D\) is idempotent, for every compact parameter set there is a neighborhood
of the group identity such that tests supported there with integral and
\(L^1\) norm one give an invertible compression throughout that parameter set.
This follows from the uniform operator-norm estimate and the geometric-series
criterion for invertibility.

The finite sum implements the Cayley–Hamilton step of Bernstein and Krötz,
*Smooth Fréchet Globalizations of Harish-Chandra Modules*, §12.1.5, Lemma 12.6.
Here compact averaging realizes the compression by an actual convolution
kernel on the covering group.
