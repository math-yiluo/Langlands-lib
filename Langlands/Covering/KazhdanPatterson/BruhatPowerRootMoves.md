# Rank-one moves for the canonical power lifts

`BruhatLiftData.unipotent_upperSLTransvection`: on an upper transvection, the
upper-unipotent section of a Bruhat lift datum agrees with the canonical root
lift `transvectionPowerLift`, by uniqueness of the homomorphic lift of the
additive root subgroup.

`rootWeylPowerLift_negOne_sq`: the Weyl lift at `-1` is the inverse of the lift
at `1`, so its square is the coroot lift `rootCorootPowerLift` at `-1`.

`transvectionPowerLift_mul_rootWeyl_negOne`: for a nonzero parameter `a`, the
lifted rank-one identity factors the root lift at `a` times the Weyl lift at
`-1` into the opposite-root lift at `a⁻¹`, the coroot lift at `a`, and the root
lift at `-a⁻¹`. The proof uses exact monomial conjugation on the lifted root
groups and the defining three-root word for the Weyl lift.
