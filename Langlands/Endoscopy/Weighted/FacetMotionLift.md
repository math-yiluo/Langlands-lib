# Lifting simultaneous cocharacter transport at the origin

`Chart.OriginModel.genericSection` in `FacetPairedWord` sends an integral
section to its generic geometric point. `genericSection_injective` lets us
check identities between integral sections on those points.

`Chart.OriginModel.lift_transporter` starts with a residue point carrying each
prescribed source cocharacter to its target. The family of pairs may be
infinite. `OriginMatrices.exists_motionTests` chooses a finite subfamily and
one torsion unit detecting all the required equations. Its order is invertible
in the valuation ring.

The torus property of the origin model gives integral sections for each
chosen pair evaluated at this unit. Their generic points commute on each side
and satisfy the required power equation. Both facts pass to sections since
the generic point map is injective. Their reductions are the corresponding
residue cocharacter values, so the given residue point intertwines them.
`FiniteTransporter.lift_commuting` gives a simultaneous integral transporter
with the prescribed reduction. Passing to its generic point and applying
the detection criterion yields transport at every parameter for every pair.

This proves `originTransporterLift` without using the bounds on residue
characteristic or the normalization hypotheses once the origin model is
given. Substitution into `motionGeometricLift_of_restriction` leaves only
compatibility of reduction with subgroup restrictions in both fields.
