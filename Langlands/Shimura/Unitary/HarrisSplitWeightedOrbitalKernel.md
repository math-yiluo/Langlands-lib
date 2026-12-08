# The weighted split orbital kernel in Harris ball coordinates

For a split parameter \(t>0\), put \(a=\cosh t\), \(c=2\sinh t\), and \(b_i=a-\operatorname{Re}z_i\) for unit complex numbers \(z_i\). The model kernel integrates the inverse power of the norm of \(a+\sum_i b_i x_i+i(B(x)+cv)\), where \(x_i>0\) and \(v\in\mathbb R\). Here \(B(x)=-\sum_i\operatorname{Im}(z_i)x_i\). The weight is \(c\prod_i(2b_i)\), the factors from the gaps involving the split pair of eigenvalues. The gaps among the compact eigenvalues are bounded independently.

`HarrisSplitWeightedOrbitalKernelStatement` bounds the weighted integral by a constant times \((\cosh t)^{-\eta}\) at exponent \(n+1+\eta\) for \(\eta>0\) and \(n\) compact coordinates. The complex line and orthant estimates give denominators \(c\) and \(\prod_i b_i\), which cancel against the weight. The remaining real power is \((\cosh t)^{n-(n+\eta)}\). Since \(\cosh t\ge e^t/2\), the bound has a finite integral in the positive split parameter.
