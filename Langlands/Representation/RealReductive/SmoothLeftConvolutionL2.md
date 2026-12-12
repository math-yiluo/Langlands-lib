# Smooth convolution of an \(L^2\) function

`RealReductiveGroup.smoothLeftConvolutionL2` integrates
\(\kappa(g y^{-1})v(y)\) in \(y\), where \(\kappa\) is a smooth compactly
supported function and \(v\) is an \(L^2\) class. Rewriting the kernel
using inversion puts the parameter in left translates of the smooth
function \(x\mapsto\kappa(x^{-1})\). Invariant differentiation of these
translates differentiates the kernel. On a compact parameter
neighborhood, each differentiated kernel is bounded and vanishes
outside a fixed compact set in \(y\). The restriction of \(|v|\) to that
set is integrable by Hölder's inequality. Differentiation under the
integral gives smoothness.

If \(v\) vanishes almost everywhere off a compact set \(K\), then the
topological support of the convolution lies in
\((\operatorname{tsupp}\kappa)K\). The integrand vanishes almost
everywhere off that product in the output variable, and compactness
makes the product closed.
