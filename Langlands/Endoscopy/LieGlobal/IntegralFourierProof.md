# Proof of Fourier invariance at the good finite places

`integralFourier` uses the compact open lattice and the annihilator
identity of `integralDuality`. In the image of the rational basis, the
local Gram matrix is obtained by applying the field embedding to each
entry of the rational Gram matrix. The symmetry extends from the basis
by bilinearity. The determinant is the image of a nonzero element and
therefore remains nonzero. These properties make the local character
of the pairing a self-dual bicharacter. The finite basis also gives the
local compactness, countability and compact open exhaustion used by
Fourier inversion.

For a compact open subgroup \(L\) equal to its annihilator,
`Tempered.DualLatticeVolume.fourierConstant` expresses the Fourier
inversion constant as
\[
  \mu(L)\mu(L^\perp)=\mu(L)^2.
\]
For `selfDualMeasure` this constant is one. The real volume is
nonnegative, so it is one. Compactness gives finiteness and allows
conversion back to the extended nonnegative measure. The indicator
is Schwartz–Bruhat by compactness and openness. Its Fourier transform
is \(\mu(L)\mathbf 1_{L^\perp}\), which now reduces to \(\mathbf 1_L\).
The proof does not enlarge the exceptional set from `integralDuality`.
