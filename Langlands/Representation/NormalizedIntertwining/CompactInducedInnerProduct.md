# The compact inner product on induced sections

`compactInducedCore` takes a positive definite complex inner product on
the algebraic tensor of the inducing blocks. It integrates that inner
product on the restrictions of two induced sections to \(K\), using a
finite Borel measure positive on nonempty open subsets. The block tensor
requires only its complex module structure.

The open right stabilizers of the sections make the scalar integrand
locally constant and hence continuous. Compactness of \(K\) gives
integrability. If the integral of a self-pairing vanishes, its
nonnegative real part vanishes almost everywhere. Continuity and
positivity on open subsets imply pointwise vanishing. Definiteness on
the tensor gives zero restriction, and Iwasawa decomposition gives the
zero section.

`compactInducedCore_extendParameterEquiv` shows that transport between
parameters preserves this pairing, since it preserves the restriction
to \(K\). This realizes the compact integral used in the normalized
adjoint relation of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.1 (4), printed pp. 607–608.
