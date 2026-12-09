# The finite coroot coefficient sum on a simple root divisor

Let \(K\) be a number field containing a primitive \(n\)-th root of unity, with \(n>1\). Use the number-field Kazhdan–Patterson cocycle data with the prescribed Hilbert-symbol values of the local Steinberg defects and a splitting over \(\mathrm{GL}_r(K)\). Let \(i,j\) be adjacent indices with \(j=i+1\), and let \(\phi_\nu\) be the flat family of an inducing section for a faithful coefficient character. The divisor hypothesis says that the Hecke character of the root power, twisted by \(|\cdot|_{\mathbb A}^{n(\nu_i-\nu_j)}\), is trivial.

`KPDivisorSectionCoefficientStatement` and `kpDivisorSectionCoefficient` give a finite sum formula at every adelic lift \(g\). Given any finite set of finite places, there is an enlargement \(S\) that contains all finite places where \(n\) has absolute value different from one. The section \(x\mapsto\phi_\nu(xg)\) is right invariant under the lifted level away from \(S\) and the archimedean places. For idèles \(a\) supported at those places the coefficient
\[
|a|_{\mathbb A}^{-1}\phi_\nu(L(a)g)
\]
descends to `SupportedRootClasses K d S`, where \(d\) has value \(n\) and \(L(a)\) denotes the canonical coroot lift. Its sum over these classes is \(n^{|S|+r_1+r_2}\phi_\nu(g)\), with \(r_1+r_2\) the number of archimedean places.

The proof applies `kpSupportedCorootCoefficient` to \(x\mapsto\phi_\nu(xg)\). Membership of the flat family in the space of sections for the twisted character gives genuineness and invariance under the lifted rational diagonals. The right translate has finite level, so the lifted level neighbourhood lemma supplies the initial finite set. The character comparison `kpEisensteinTwist_powerCoroot_eq_one_of_divisor` makes the twisted character one on the power coroot. The remaining torus factor is its half modulus. For the coroot at \(a^n\) the diagonal coordinates contribute exponents \(\rho_i\) and \(-\rho_j\) to \(|a^n|_{\mathbb A}\), and \(\rho_i-\rho_j=1\) for adjacent indices. This gives the norm equivariance needed for the finite sum.

The formula implements the arithmetic coefficient sum in the simple-root divisor comparison of Kazhdan and Patterson, *Metaplectic Forms*, pp. 107–113.
