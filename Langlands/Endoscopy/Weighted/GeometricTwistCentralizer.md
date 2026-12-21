# Geometric centralizers in the parametrization

`GeometricTwistCentralizerStatement` isolates a group argument for the
connected subgroup in the denominator of the fibre count in Waldspurger,
*A propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153.
For a strongly regular twisted element the neutral centralizer is a torus.
Over an algebraically closed field its points have roots of every positive
order, and they have finite index in the full geometric centralizer.
`HasAllRoots` and `IsGeometricTorusPart` express just these group
properties. They impose no divisibility condition on rational points.

Let \(N\) centralize \(\eta\) and have finite index in \(I\). Let the
exponential be equivariant and injective on an invariant domain containing
\(Z_0\), and assume \(Z_G(\exp(Z_0)\eta)\subset I\) and divisibility of
the stabilizer of \(Z_0\) in \(N\). For any \(y\) and any fixed vector
\(Z\) in \(y(NZ_0)\) for the given \(\Gamma\)-action, put
\(\delta=\exp(Z)y\eta y^{-1}\) and \(D=yNy^{-1}\).
Then
\[
 Z_G(\delta)\cap D=\operatorname{Stab}_D(Z)
\]
is divisible and has finite index in \(Z_G(\delta)\).
If \(g^{-1}\delta' g=\delta\) and \(C\) is a divisible finite-index
subgroup of \(Z_G(\delta')\), then \(g^{-1}Cg=Z_G(\delta)\cap D\).

Indeed write \(Z=ynZ_0\) with \(n\in N\) and transport the calculation
by \(yn\). At the base point, equivariance and injectivity identify the
intersection with the Lie stabilizer, and finite index follows by
restriction from \(I\). Uniqueness follows because every divisible
subgroup is contained in each finite-index subgroup. The permutation action
on the finite coset space kills a divisible subgroup, as one sees by
extracting roots of order the factorial of the size of the space.
