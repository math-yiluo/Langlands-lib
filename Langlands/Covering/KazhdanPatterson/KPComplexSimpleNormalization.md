# Holomorphy of the normalized complex simple-reflection integral

For adjacent coordinates \(i,j\), put \(u=s_i-s_j\) and \(d=k_j-k_i\). The root character on the \(n\)-th power coroot has complex gamma argument \(z=n(u+|d|/2)\). `KPComplexSimpleNormalizationStatement` gives a holomorphic continuation of the normalized integral evaluated on any group element for \(n>0\) and \(n\operatorname{Re}(u)>-1\). On \(\operatorname{Re}(u)>0\) the continuation \(N\) satisfies \(D(1+z)N=D(z)I\), where \(D=1/\Gamma_{\mathbb C}\) and \(I\) is the original complex simple-reflection integral.

At a unitary argument, `kpComplexSimplePolar` gives the Mellin formula on the convergence half-plane. The compact amplitude is continuous on the closed unit disk and \(C^2\) near the smaller disk used by `kpComplexPolarMellinContinuation`. That continuation supplies the factor \(D(z)\) and is holomorphic for \(\operatorname{Re}(u)>-1\). On the stated strip \(1+z\) has positive real part, so \(D(1+z)\) is nonzero and the quotient is holomorphic. For any group element, Iwasawa decomposition and the simple-reflection covariance give an additional principal series character on the diagonal factor. Its dependence on \(s\) is entire.

This is the complex rank-one normalization in the argument of Kazhdan–Patterson, *Metaplectic forms* (1984), §§I.6 and II.1.
