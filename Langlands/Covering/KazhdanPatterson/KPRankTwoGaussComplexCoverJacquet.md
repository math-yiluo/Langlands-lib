# The Jacquet integral on a split complex cover

The local integral in Kazhdan and Patterson, *Metaplectic forms*, §II.3,
p. 130, includes the actual local additive character and the right translate
of the section. In product coordinates on the complex cover, a genuine
section is the product of its central character \(\varepsilon\) and a
section on \(\mathrm{GL}_2(\mathbb C)\). The arithmetic product
identification `KPRankTwoAdelicCoverData.gaussComplexCoverEquiv` uses the
triviality of the kernel character at a complex place and the isomorphism of
the completion with \(\mathbb C\). It preserves the coefficient group
\(\mu_n(K)\) and transports the linear projection through this isomorphism.

`kpRankTwoGaussComplexCoverJacquetIntegral_translate` uses split lifts of
the upper-root group and the reversing permutation. The two diagonal lifts
may carry central factors, which multiply the integrand by the corresponding
values of \(\varepsilon\). Transport of the Haar measure through the inverse
completion isomorphism gives the integral in the scalar complex coordinate.
The rank-two linear translate formula supplies the two normalized diagonal
weights and the Haar Jacobian \(\lVert a\rVert^2\).

The remaining phase is \(x\mapsto\psi(-e^{-1}(ax))\), where \(e\) identifies
the local field with \(\mathbb C\) and \(\operatorname{diag}(a,1)\) is the
linear right translate. This phase is continuous when the local character
and \(e^{-1}\) are continuous, and its value at zero is \(1\).
