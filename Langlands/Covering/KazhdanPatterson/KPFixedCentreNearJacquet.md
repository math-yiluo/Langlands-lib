# Nonzero covered Borel quotients outside a finite set

For the regular place of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§19–20, pp. 84–86, one can choose a finite place away from an arbitrary finite set. The following consequence of cuspidal spectral attachment and the local lifting identity supplies a nonzero source term for the contracting tests there.

For fixed cuspidal realization and completion identifications, `KPTraceCoverData.HasBorelTargets` means that every fixed-centre target at the given place has nonzero coinvariants for the split unipotent radical of the standard Borel. This property alone does not assert existence of a target.

`eventually_hasBorelTargets` takes bicontinuous completion identifications. It uses `cuspidalSpectralAttachmentExistence` to choose a spectral presentation of the cuspidal realization. Outside its finite exceptional set the local component in the presentation is irreducible, admissible and has spherical fixed vectors. As in `KPGlobalLiftSpectrum`, the ordinary representation in a target remains irreducible after transport through the completion isomorphism. Its isotypic part fills the local restriction of the cuspidal realization and hence the included component of the presentation. Irreducibility gives an equivalence with this spherical component.

The completion topology agrees with the canonical topology of the local field model. The finite-place cocycle has the required diagonal values and its pairing is the inverse Hilbert pairing. Applying `IsKPCharacterLift.borel_nontrivial_of_spherical` now gives the conclusion uniformly in the chosen target, central character and local splitting data.

`eventually_nearSource_borel` specializes this result to the local representations at the source index `none` in `IsNearModel`. No assumption on the other indices is used in the specialization.
