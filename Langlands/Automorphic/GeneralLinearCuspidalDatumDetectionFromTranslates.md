# Block constant terms detected by translated packet pairings

`GeneralLinearCuspidalDatumDetectionFromTranslatesStatement` concerns a vector
\(y\) of canonical \(L^2([\mathrm{GL}_{r+1}])\) and a block shape. Suppose
the periods of \(y\) along the strict refinements vanish. Suppose every
right translate of \(y\) is orthogonal to the packet spaces of the cuspidal
data of this block shape with trivial positive split-centre action on each
block. Then the norm-one period of \(y\) along the block parabolic vanishes
almost everywhere.

The proof uses the recovery theorem for bi-finite convolutions. Strict
refinement periods remain zero after the integrated right action, so the
block constant term of the smooth representative is relatively cuspidal.
For each packet, its inner product with the convolved vector is the integral
of its inner products with the right translates of \(y\) against the
convolution kernel. This integral vanishes by the translated orthogonality
hypothesis.

Packet unfolding gives integrability and vanishing of the unfolded
pairings for the convolved vector. The standard block parabolic and the
given proper rational parabolic give the same norm-one fundamental domain.
The continuous representative identifies its period with the standard
constant term almost everywhere. Uniform derivative growth for the
smoothed representative allows
`generalLinearCuspidalDatumSmoothPairingDetection` to conclude that this
period vanishes. The recovery theorem then gives vanishing for the original
vector.
