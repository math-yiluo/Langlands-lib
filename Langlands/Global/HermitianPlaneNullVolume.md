# Finite covolume of the isotropic stabilizer

For a rational diagonal form with symmetric unit coefficients, suppose the
rational isometries have finite covolume in the product of the real and
finite adelic groups. Then the rational stabilizer of $(0,1,0)$ in the
hyperbolic extension also has finite covolume.

The projection and section from `HermitianPlaneNullProjection` apply at both
factors. The section carries rational isometries into `planeDiagonal`, since
the diagonal block acts by scalar extension and the two other coordinates
are unchanged. The unrestricted shears from `HermitianPlaneNullParameters`
with $t=1/2$ are compatible with scalar extension by the pure tensor formula
for the diagonal pairing. Thus diagonal rational parameters give rational
kernel elements.

`compact_adelicPlaneNullKernel` constructs a compact set meeting every kernel
orbit under left translation by rational kernel elements. Use the two compact
sets from `hasCompactAdditiveReduction` in each vector coordinate, obtaining
one rational vector $p$ that reduces the first block of the opposite column
at both factors. Multiply on the left by the shear with parameters $(p,0)$.
For the resulting middle coordinates use additive reduction once more with
a common rational scalar $z$. The central shear with parameters $(0,z)$
leaves the reduced vector block fixed. The central translation identity
shows that the result lies in the continuous image of the product of the
compact parameter boxes.

The kernel is closed by continuity of the projection. With the compact cover,
the continuous splitting and the assumed finite quotient measure of the
diagonal group, `Semidirect.isFiniteMeasure_haarQuotientMeasure` gives the
finite quotient measure of the full stabilizer. Converting back to a finite
Haar domain proves `hasFinitePlaneStabilizerVolume_zero`.
