# Smooth parameter schemes for the Picard stack of a family of curves

`smooth_of_curvePicardPresentation` gives smoothness over the base of a
scheme carrying a locally finite type smooth presentation of the Picard
stack. It assumes properness of the family, a locally noetherian base,
and fibres of dimension at most one.

For an elementary local Artinian quotient \(B'\to B\), the scheme
over \(\operatorname{Spec} B'\) in the lifting problem is noetherian
and separated by properness. Its residue fibre has the same underlying
topology via a nilpotent closed immersion, so its dimension is at most
one. `AffineBaseChangeKernel.ker_pow_eq_bot` shows that the immersion
from the family over \(B\) has square-zero kernel. This kernel is
quasi-coherent and its second cohomology vanishes by
`noetherianSeparatedQuasicoherentVanishing`. Consequently
`SquareZeroPicardObstruction.lineBundle_lift_iff` lifts the line bundle
from the given \(B\)-point of the presentation to \(B'\).

The fibre of the presentation at this extended bundle is represented
by a smooth scheme over \(\operatorname{Spec} B'\). The original
atlas point and the identification with the restricted bundle give
a point of this smooth fibre over \(B\). Smoothness lifts that point
to \(B'\). Its atlas coordinate solves the original lifting problem,
and `ArtinianLiftingSmooth.smooth_of_liftsArtinian` gives smoothness
of the parameter scheme.

The obstruction argument is from Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), `bosch-lutkebohmert-raynaud-1990-neron-models`,
§8.4, Proposition 2 (printed p. 232, PDF p. 239).
