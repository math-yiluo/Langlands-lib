# The Lie algebra action of an involution on units

Let \(G\) be realized in the units of a finite-dimensional real algebra with
Cartan involution induced by the algebra involution \(\dagger\). An algebra
involution \(\sigma\) commuting with \(\dagger\) acts by
\(\theta(g)=\sigma(g^{-1})\) on units. Assume a group endomorphism \(\theta\)
of \(G\) realizes this action under `R.toUnits`.

`MatrixInvolutionTwistCompatibilityStatement` gives the restriction of
\(\theta\) to \(K\), the real Lie endomorphism \(D_0X=-\sigma(X)\), and its
complexification \(D\). The real Lie map is compatible with the exponential.
The complex map carries \(\mathfrak k\) into itself and intertwines the adjoint
action of \(k\) with that of \(\theta(k)\).

Clozel's twist of \(\mathrm{GL}_n(\mathbb C)\) and its action on relative
cohomology use these compatibilities for \(\sigma(X)=JX^*J\). The statement
isolates the identities for any such matrix realization. The formula for
\(D_0\) follows from \(\sigma(\exp X)=\exp(\sigma X)\) and inversion on the
exponential curve. Commutation with \(\dagger\) preserves the compact group
and its Lie subalgebra. Applying \(-\sigma\) to the conjugation formula
\(kXk^{-1}\) gives the adjoint identity.
[Clozel 1991, §3.2, pp. 109–110](https://www.numdam.org/articles/10.1007/BF02699257/)
