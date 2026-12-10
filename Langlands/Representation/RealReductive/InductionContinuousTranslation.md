# Translation of continuous covariant functions

A continuous function on the group that has the covariance of normalized
induction can be approximated uniformly on any compact set by smooth
covariant functions. The convolution construction in `InductionSmoothing`
applies to this compact set. The bump is supported where translating the
function changes its values on the set by a uniformly small amount. Right
covariance passes through left convolution, and `isSmoothAlong_kernelIntegral`
gives smoothness along the one-parameter subgroups.

For a fixed \(g\), smooth approximants converge uniformly on \(K\) and on
\(g^{-1}K\). The compact Haar probability measure bounds the \(L^2\) norm
by the supremum norm on \(K\). The pair of restrictions of the continuous
function and its left translate therefore belongs to the closed graph of
the Hilbert space action by \(g\).
