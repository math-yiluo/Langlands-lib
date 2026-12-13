# The prescribed cuspidal Satake parameters

`KPSphericalCuspidalFamily.parameters` restricts the attached system of a member of `KPSphericalCuspidalFamily` to the complement of the test set $V$. These are the prescribed parameters in `KPInvariantSpectralExpansionStatement`. The following two properties of this family are internal consequences of spectral attachment and the unitary theory of cuspidal representations.

* `unitary` gives a unitarizable spherical realization at **each** place outside $V$. In particular the uniform bound and adjoint identity in `KPUnitarySatakeExpansion` apply there.
* `isobaric` gives `KPHasIsobaricParameters` for the one-term datum of the cuspidal class. Indeed, the attached system also serves for the singleton after identifying its rank. The attachment theorem for a singleton reduces the Euler polynomial comparison to reflexivity.

The local argument in `kpUnitarySatakeParameter_of_splitCentre` applies to any cuspidal operator realization trivial on the split centre, with an attached system. Write $P$ for a presentation giving that system. Choose a second presentation $Q$ with irreducible admissible finite factors. Triviality on the split centre gives a unitary central character, so the factors of $Q$ are unitarizable. At a place where the system is defined, the standard Hecke operator scalars pass from the realization to $Q$ by the comparison of presentations.

For nonvanishing, the realization has a nonzero spherical vector by $P$. The images of intertwiners from the local factor of $Q$ span the realization. If that factor had zero spherical space, the unit of the spherical Hecke corner would act there by scalar zero. The scalar action passes to the spherical space of the realization by `Hecke.cornerAction_scalar_of_isotypicPart_eq_top`. This contradicts the identity action on the given vector. Thus the change of presentation needs no enlargement of $V$.
