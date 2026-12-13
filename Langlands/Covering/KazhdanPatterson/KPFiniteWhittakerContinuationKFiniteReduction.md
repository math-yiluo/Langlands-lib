# Reduction to Whittaker continuation on compact-finite sections

`kpFiniteWhittakerContinuationKFiniteProperties_of_eisensteinWhittakerOnSections`
proves the compact-finite analogue of the deduction of Corollary II.2.4
from parts 1 and 3 of Theorem II.2.3 in Kazhdan and Patterson,
*Metaplectic forms*, pp. 121–122. The input is
`KPEisensteinWhittakerOnSections` with the submodule
`kpArchimedeanFiniteEisensteinSections` for each inducing character.
It includes the normalized holomorphy and residue limits on this submodule.
The output `KPFiniteWhittakerContinuationKFiniteProperties` concerns
the same cover, with the supplied local splittings over the complex places.

Apply `kpFiniteWhittakerOnSections_of_eisensteinWhittakerOnSections`.
The submodule is contained in the full inducing space by its definition
as an intersection. Every `IsKPComplexKFiniteFlatFamily` is flat, and
`exists_kpComplexKFiniteFlatFamily_continuation_ne_zero` supplies a
reference family with nonzero continued value at each chosen parameter.
Thus the division used to prove holomorphy in the closed chamber uses an
entire continuation even on its boundary. In the exceptional residue formula
the base is strictly dominant, so the factor there is the original integral.
