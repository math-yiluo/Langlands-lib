# Algebraic and spectral ellipticity for regular Harris similitudes

`regularRealEllipticity` proves `RegularRealEllipticityStatement`. For a
regular rational similitude, the real point lies in an elliptic maximal torus
exactly when the squared absolute value of every eigenvalue in every real
Harris chart equals the multiplier. This compares the ellipticity condition
in Kottwitz, *Inventiones Mathematicae* **108** (1992), §§3–5, with the
spectral condition on the real orbital integrals.

The forward implication uses `spectralEllipticity_of_isElliptic`. In the
converse, `regularRealMaximalTorus` realizes the centralizer of the real
point as a maximal torus containing it. The scalar torus factors through
this centralizer because it is central. Composing the scalar map with
the multiplier gives squaring.

The multiplier kernel embeds as a closed subgroup of the real similitude
group, with its affine real point topology. Its image has multiplier one
and commutes with the original point. It therefore lies in the centralizer
on the absolute-multiplier-one slice, which
`KottwitzReal.isCompact_sliceCentralizer_of_isRegularElliptic` proves compact.
The kernel has compact real points by the closed embedding.
`compactKernelCentrality` then makes every real split subtorus of the
maximal torus central in the ambient group.
