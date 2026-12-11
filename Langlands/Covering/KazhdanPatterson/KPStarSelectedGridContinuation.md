# Selected continuation of star averages

`HasKPSelectedArchimedeanGridContinuation` states the continuation needed
for one archimedean term in the selected finite grid. For each presentation
of the infinite Hecke characters, the joint kernel is integrable in the
Eisenstein convergence set sufficiently far to the right in every
input inversion gap. Its integral multiplied by the product of the
infinite reciprocal factors agrees there with a function holomorphic on
the common strip.

`KPStarSelectedGridContinuationStatement` assumes a star average with a
factorization into a selected term and a product over omitted places, whose
factors take the value one at the identity. The selected set consists of all
infinite places and a finite set of finite places. If the archimedean
continuation holds for every finite grid argument, the selected integral
satisfies `HasKPSelectedSphericalContinuation`.

The proof uses the joint continuity of the averaging integrand and
parametric integration on the compact quotient to obtain continuity of
the average. It interpolates the finite selected coordinates with
`kpSectionAverageFinitePlaceTensor` and transports the grid to the original
finite-place index set. The slice-span theorem makes each interpolating
factor a smooth local induced section. The finite-place normalization then
supplies its entire continuation after multiplication by the reciprocal
local factors, for the Haar measure obtained from the one giving the
integer ring measure one.

The proof takes a common bound for the finitely many archimedean terms and
uses `kpSelectedGridContinuation` to integrate and normalize the sum. This
is a specialization of the selected product integral and finite
interpolation to the star character of the averaging quotient.
