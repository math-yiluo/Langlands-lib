# Diagonal phase averaging on the unitary degree filtration

The operator `phaseAverage ds` sends a continuous function \(\psi\) on
\(U(n)\) to the Haar average of \(\chi(a)\psi(a k)\) over the diagonal torus.
Here \(\chi\) is the phase of the inducing character. Right invariance of
torus Haar measure gives the transformation law
\((\operatorname{phaseAverage}\psi)(b k) =
\chi(b)^{-1}(\operatorname{phaseAverage}\psi)(k)\).

Left translation by a fixed unitary matrix preserves the polynomial degree in
entries and their conjugates. The degree space is finite-dimensional and
closed, so the integral stays in that space. The phase has modulus one,
which gives the sup norm bound and transfers pointwise difference bounds
uniform over diagonal translates. Evaluation is a continuous linear map,
so if every weighted translate agrees at a point then the average takes
that common value there.

For a profile \(\kappa\) with the forward phase, the functional
\(\psi\mapsto\int_{U(n)}\kappa(k)\psi(k)\,dk\) is continuous and linear.
The proof realizes it by inversion, convolution, and evaluation at the
identity. The forward phase absorbs the scalar in each weighted translate
of \(\psi\). Left invariance of unitary Haar measure then gives the same
pairing for each translate and for its average.

The construction follows from the phase character of
`ComplexPrincipalSeriesExtension`, the degree-preserving translations of
`UnitaryConvolutionDegree`, and invariance of Haar probability measure.
