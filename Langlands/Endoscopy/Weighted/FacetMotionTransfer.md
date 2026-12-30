# Transferring a rational point with prescribed reduction and direction pairs

The module separates two inputs to a comparison of normalizers at two tame
positions. It states the inputs as internal auxiliary propositions and proves
`Chart.OriginModel.exists_motion_partner` conditional on them.

* `MotionGeometricLiftStatement` asks for independence of the local field at
  the origin. Given the rank and good characteristic bounds, two inclusions of
  charts normalized by the same words, and origin models of the enclosing
  groups with the same rational normalized split chart, consider integral
  lifts of a given residue point. A lift is required to come from the geometric
  subgroup and to conjugate each prescribed pair of cocharacters. If such a
  lift exists over the first separable closure, the statement asks for one over
  the second. This formulation is motivated by reduction of the transporter of
  the cocharacters in the subgroup.
* `MotionTameParametersStatement` asks for coordinates as in
  `OriginFibre.TameParameters` on the constrained fibre over one field. Both
  charts realize the compatible transports, are normalized by the given words,
  and contain maximal split apartments. The shifts have the prescribed values
  on the whole character lattice and the difference of positions is invariant.
  For a relation covering all invariant cocharacters in both directions the
  constrained fibre is assumed nonempty and Galois stable. The intended local
  coordinates are those of a coset of the congruence subgroup centralizing the
  source cocharacters.

To prove the conditional comparison, the first rational point gives a point
of the constrained fibre. Remove both shifts using `motionFibre_nonempty_iff`,
apply geometric lifting and restore the second pair of shifts. The two-field
comparison `shiftedFibre_galois` makes the ambient fibre stable, and
`motionFibre_stable` preserves the conjugation constraints. Apply the second
input over the second field. `OriginFibre.TameParameters.exists_fixed`
then supplies a fixed point. Descend this
geometric point by `OriginFibre.exists_geometric`. This gives the required
rational point with the same shifted reduction in the enclosing group.
