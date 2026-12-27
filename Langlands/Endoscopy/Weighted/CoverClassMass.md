# An index ratio attached to the original rational class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, permits a choice of Haar measure on the original regular stabilizer. Section 5.3, p. 151, uses the transported measures when comparing maximal tori. `ClassChart.classMass` is an index ratio independent of the choice of Haar measure.

Regularity supplies a largest compact subgroup of the original torus. `compactImage` regards it as a subgroup of the original centralizer. Pass to the quotient of the rational points of that centralizer by the image of the simply connected cover of its derived group. `classMass` is `projectedMass` of the images of the integral level and `compactImage` in this quotient.

`ratio_eq_classMass` uses the integral preimage identity of the cover model and the stabilizer computation at a refined representative. Every commutator lifts to the simply connected derived cover. The formula `StabilizerUnits.intrinsic` therefore applies, and uniqueness of the largest compact subgroup identifies the subgroup used at the representative with the one chosen before refinement.

`unitMass_eq` and `unitMass_independent` show that all refinements of that original class give this same ratio, even if the covering integral model is changed within `TorusModel`. No identification between different original rational classes is needed for this result.

`NormalizedAt.class_mass` identifies the ratio with the volume of the largest compact subgroup of each covering stabilizer under two explicit assumptions. `CompactUnit` gives the original stabilizer's largest compact subgroup mass one, and `NormalizedAt` relates the covering measures to the original measure by the product normalization. The proof combines `NormalizedAt.mass` with `unitMass_eq`. A general `ClassChart` alone does not specify the first normalization. Rescaling the original stabilizer measure leaves the ratio unchanged.
