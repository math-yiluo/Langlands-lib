# Symmetry and subtraction on common spectral spaces

`WeylTraceStatement` gives the symmetrization used in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
IX.8.6, printed pp. 1127–1129 (especially p. 1128), and the subtraction at
the start of IX.8.7, pp. 1129–1130. It uses the analytic estimates and
separation from IX.8.4. The common Weyl-invariant index set and its
measured spectral spaces are supplied in `AffineSpectrum`.

`WeylTrace.columns` reads these same indices, spaces, measures and
characters as `TraceSpaces` for use with transfer matrices. `Expansion`
requires rapid smooth coefficients in the sense of `TraceControl.Rapid`,
integrability of each product with the character, and convergence to the
prescribed functional at every test. `Solution` adds Weyl symmetry.
As in `AffineSpectrum`, the scalar in
$u_i(x)=z(g,i)u_{gi}(gx)$ is the multiplier of the character evaluation.
With linear traces and $g\sigma=r\sigma_g$ this gives $z=r^{-1}$ for the
bilinear integral. The literal factor $r$ in IX.8.4 (3) agrees in the case
$r^2=1$. See `AffineSpectrum` for the normalization and source comparison.

The hypotheses include affine isometric Weyl coordinate changes, Borel
measures positive on nonempty open sets, an integrable inverse polynomial
weight on each plane, and the bounded character approximation of
`AffineSeparation`. Given `TraceEstimatesStatement`, `AffineSpectrumStatement`
and `AffineSeparationStatement`, averaging a rapid expansion produces a
solution, two solutions on the same spaces agree, and subtraction of
solutions gives a solution for the difference. Only rapid solutions are
compared here. The pointwise kernels in the proposition of IX.8.7 have a
different, polynomial growth condition.
