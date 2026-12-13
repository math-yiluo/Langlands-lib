# The lift fibre determined by an outside spectrum

`kpOutsideLiftFibre` is the set of subspaces satisfying the relation used
in `KPInvariantSpectralExpansionStatement` for a given spherical cuspidal
family member. A subspace must lie in the prescribed set, be discrete with
the specified coefficient character, and lift to the realization at every
finite place outside the test set.

For a subspace belonging to at least one such fibre, `kpOutsideLiftSpectrum`
chooses a witnessing family member and takes its outside spectrum.
`kpOutsideLiftSpectrum_eq_iff` proves that this parameter equals the outside
spectrum of a member precisely when the subspace lies in that member's fibre.
In particular the value is independent of the witness. The definition requires
a witness of existence and assigns no parameter to a subspace without a lift.

## Proof

* `kpOutsideSpectrum_eq_iff` identifies equality of the outside functions with
  equality of the full cuspidal classes. In one direction equality away from
  the finite test set yields equality of Euler polynomials almost everywhere.
  Apply the Euler constituent recovery part of `cuspidalSpectralRigidity` to
  two singleton families, using `sameEulerPolynomials_finiteSum_one` on each
  side. Injectivity of `ofFixedRank` gives equality of the fixed-rank classes.
  Conversely `HasSpectralSystem.eigenvalues_eq` compares two systems attached
  to one class at every common unramified place.
* `IsCuspidalRealizationLocalComponent.of_isoClass_eq` restricts an equivalence
  of the whole operator realizations to the finite action and then to a local
  group. Postcomposition preserves nonvanishing by injectivity and carries
  the isotypic part into the new one. Surjectivity makes that part the whole
  space. Thus `IsKPFinitePlaceGlobalLift.of_isoClass_eq` can retain both local
  representations and the character lift, changing only the linear local
  component witness. It follows that equivalent realizations give equal fibres.
* For two lifts of one subspace, `kpOutsideSpectrum_eq_of_lifts` gives equality
  of the parameters under the Steinberg coefficient and completion continuity
  hypotheses. In the reverse direction, equality gives equivalent realizations
  by the first step, hence membership in the second fibre by the second step.
  `kpOutsideLiftFibre_mem_iff` expresses this for any given initial lift.
  Applying it to the chosen witness proves the characterization.
