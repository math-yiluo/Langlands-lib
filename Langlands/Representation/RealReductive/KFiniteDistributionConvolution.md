# Convolution of a Cartan wave kernel with a compactly supported distribution

The enveloping operators and the compact density operators commute with
left translation. This property is preserved by transport through a
smooth \(K\)-automorphism and by the algebra operations. Consequently
left convolution by a distribution \(u\) on a test \(k\) is obtained by
inverting \(k\), applying \(u\), and inverting the result. The definition
`leftDistributionConvolutionTest` makes this a linear map of \(u\).

The support bound for the distribution operators gives the support of
the convolved test inside \(K\operatorname{supp}(k)\). For the Cartan wave
kernel this set is in the tube of the profile radius. To compute its
pairing with a test \(f\), apply integral exchange to
\((x,y)\mapsto k(y^{-1}x) f(x)\). Haar change of variables in \(x\) gives
\(\int k(g)f(yg)\,d\mu(g)\), the shifted wave average of \(f\) at \(y\).
Thus the pairing of the regularized distribution with \(f\) equals
application of \(u\) to the wave average followed by evaluation at the
identity.
