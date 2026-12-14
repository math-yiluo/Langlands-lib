# Spherical lifts in the selected outside fibre

`kpTraceSphericalLift` encodes local data for one subspace of the covering
$L^2$ space. It asks for a local isotypic component, a character lift to a
linear representation and an equivalence of that representation, transported
through the completion isomorphism, with a spherical model having the specified
Hecke spectrum. It places no global cuspidality condition on the linear model.

`IsCuspidalRealizationLocalComponent.of_sphericalHeckeSpectrum` identifies such
a model with the local component of a given cuspidal realization when the
parameter agrees with its attached spectral system at an unramified place.
A presentation of that system supplies an irreducible admissible local factor
with the same spectrum. `sphericalHeckeSpectrumDetermination` gives an
equivalence with this factor. Composing with the inclusion of the factor in
the restriction gives an injective intertwiner, which is nonzero because the
factor has a nonzero spherical vector. Irreducibility of the global realization
then implies that the isotypic part is the whole restriction.

`kpTraceSphericalLift.outside` uses `kpTraceSatakeFamily.fiber_iff` to identify
the entire parameter family with `kpLinearParameters` of the selected class.
`kpLinearParameters_apply` expresses it using a system for the prescribed
realization with exceptional set contained in $V$. At each place outside $V$
the preceding identification supplies the linear component required by
`IsKPFinitePlaceGlobalLift`, keeping the given covering component and the
local lift. Existence of the local character lifts is a hypothesis.
