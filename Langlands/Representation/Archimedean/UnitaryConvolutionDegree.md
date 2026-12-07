# Unitary polynomial degrees and left convolution

`degreeLE n N` is the \(N\)-th submodule power of the span of \(1\), the
matrix entries on \(U(n)\), and their conjugates. These subspaces are
finite-dimensional, are increasing, and exhaust the polynomial algebra
of `UnitaryFinitePolynomial`. Matrix multiplication and conjugation express
the translated coordinates as linear combinations of coordinates, so both
left and right translation preserve each subspace. `continuousDegree n N`
views this filtration in the sup-norm space of continuous profiles.

`leftConvolution` is the bounded linear operator
\((w*f)(x)=\int_{U(n)}w(k)f(k^{-1}x)\,dk\). It commutes with right
translation. With normalized Haar measure, averaging left translates of
the input preserves its degree bound. Left and inversion invariance give
the formula \(\int_{U(n)} f(y)w(xy^{-1})\,dy\), an average of right
translates of the kernel with scalar weights. Thus a polynomial kernel
imposes its degree bound on the output for any continuous input. Both
arguments use closedness of the finite-dimensional degree subspaces in the
supremum norm.

This filtration and its convolution properties follow the submodule-power
construction in `OrthogonalConvolutionDegree` and use the entry and
conjugate-entry generators of `UnitaryFinitePolynomial`.
