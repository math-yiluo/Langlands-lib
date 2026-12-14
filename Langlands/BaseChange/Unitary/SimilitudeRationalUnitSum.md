# Positivity of ordinary unit sums at rational points

`similitudeUnitStableSum_via_productLevels` proves `SimilitudeUnitStableSum`. The uniform level membership theorem `eventually_mem_similitudeProductLevel` applied to a singleton gives the first assertion. For a rational element, remove also the retained finite set so that the ordinary test is the level indicator.

## Closedness of the orbit

`SimilitudeTraceNormalization.isClosed_rationalOrbit` uses compactness of the positive rational quotient to obtain compactness of the quotient of the norm-one group by its discrete rational subgroup. The compact quotient orbit theorem applied with the identity automorphism gives a closed orbit in the norm-one group. Normality puts every adelic conjugate in this subgroup. The norm-one projection is a homomorphism fixing the subgroup, so applying it to the conjugating equation gives a norm-one conjugator. The full orbit is therefore the image of the closed orbit under the closed inclusion.

`isClosed_placeOrbit` pulls this closed set back by the continuous map replacing one adelic coordinate. In one direction insert a conjugator at that place and in the other project an adelic conjugator there.

## Quotient masses

`similitudeUnitOrbitalMass_eq` evaluates the orbital integral of an indicator by the real measure of the inverse image of the level on the centralizer quotient. This gives nonnegativity for each term with the real measure convention, even without a finiteness hypothesis on the other orbits.

The representative covering the rational element has the same closed orbit. Its orbit map is a closed embedding, so the inverse image of the compact open level is compact and open. It is nonempty since the rational element belongs to the level. The compatible quotient measure is regular with full support, giving a finite strictly positive mass. `similitudeUnitSum_pos` sums the nonnegative real masses and uses this one positive term. The exceptional set is independent of the representatives and the compatible measures.
