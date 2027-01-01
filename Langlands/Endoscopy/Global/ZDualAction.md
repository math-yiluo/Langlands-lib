# Intertwining the actions on the dual groups

This is the passage from compatible torus actions to the pointwise choice
of lifts for the restriction of the action in Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, §2.2, p. 21. It uses the matrix
formulations `DualModel.isDual` and `Realization.outer`.

`ZDual.intertwines_of_tori` assumes an inclusion of dual groups with two
properties. Its image and the centre generate the target. Also, compatible
conjugations normalizing the chosen tori and groups agree on the included
group up to an inner automorphism by a source element. For a Galois element
choose lifts in both models acting by the prescribed actions on the two
tori. The map of tori is defined over the base field, so the actions are
compatible by naturality on cocharacters. The second hypothesis supplies
an inner correction. Any prescribed target lift differs from the chosen
one by a product of a central element and an included element. The central
factor acts trivially, and the other factor combines with the correction to
give the required source lift.

`ZDual.datum_lift` then realizes the action of a prescribed source lift
on the dual group by conjugation in the endoscopic datum. Choose an
element of the datum over the Weil element using `split`. Its action
agrees with that of a Galois lift multiplied by an element of the dual
group by `outer`. The ratio of the prescribed lift to this product lies
in the dual group by equality of Galois projections. Left multiplication
by this ratio yields the desired element of the datum.
