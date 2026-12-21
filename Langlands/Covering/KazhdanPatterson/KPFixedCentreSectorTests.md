# Local tests on a fixed central sector

These lemmas connect [type selection](KPFixedCentreWeightedSelection.md)
with the local models `IsSectorModel` of a full central sector. Fix a family
of local targets `IsFixedCentreTarget` with the same central character.

* `sector_type_tests` proves `HasKPTypeTests` with support over regular
  powers. At each place adjoin the target using `kpWithSource`. All the
  models are admissible, irreducible, genuine for the given coefficient
  character, and have the same full central character. Hence
  `exists_kpFreePowerTest` interpolates unrestricted traces on each finite
  subfamily. By `HasKPSlicedPrescription.indicator_of_interpolation` the
  indicator of the target type can be realized on that subfamily and on
  all equivalent types. Include the target to ensure its trace is one.
  No lift of a sector model is needed in this construction.
* `sector_elliptic_value` takes a nonzero trace on a test supported above
  regular elliptic powers. Applying `hasKPEllipticStarValue_of_trace` to
  that very model gives `HasEllipticStarComponent`. This yields a nonzero
  character value and makes no assertion of square integrability.
* `sector_lift_iff_equiv` applies `globalLift_iff_target_equiv` to the
  isotypy in the sector model and the central action on the underlying
  subspace. It identifies agreement with the target type with the
  finite-place global lift condition for that subspace.

## Avoiding incorrect types on lists

`LiftsOnListedTypes` assigns a finite list of indices to each finite place.
Away from an exceptional place `b`, if the component of the chosen index
is equivalent to a listed component, it must lift. This expresses simultaneous
avoidance of the listed incorrect types without choosing any representatives
of the quotient by equivalence. If the index itself appears on each list away
from `b`, reflexivity gives lifting everywhere away from `b`.

`liftsOnListedTypes_of_equiv` combines `sector_lift_iff_equiv` on a finite set
`Y` with `LiftsOutside` for `Y` enlarged by `b`. Only the lists at places of
`Y` need to be used to establish the condition on all finite places.
