# Comparing Levi masses by subdividing the segment

`leviMassStatement` proves `LeviMassStatement`. For the two inherited
parabolics with the same Levi and parabolic root sets, the equality is
\[
    J.\mathrm{leviMass}\ U\ 1 = J'.\mathrm{leviMass}\ U'\ 1 .
\]
These are the masses of the intersections of the rational Levis with the
position compacts, each measured with its own integral model normalization.
This compares the Levi factor in Waldspurger, *Endoscopie et changement de
caractéristique*, Ann. Inst. Fourier 59 (2009), §6.9, formula (14), p. 1807,
in the identity case of `FacetLeviMass`. The argument allows every common
position in the statement.

## Matching the full fixers

`ontoAtOrigin` applies `originSurjective_of_parameters` to
`OriginFibre.tameParametersStatement`. Thus the full fixer reaches every
point fixed by \(\theta\) and twisted Frobenius in the geometric reduction.
The lemma `reduction` combines surjectivity with the known properties of
reduction at the origin. Shifting to the origin gives a point reduction,
which yields the fixer reduction and then the geometric reduction.

The lemma `matching` distinguishes positions by the denominators of their
root values. If all denominators are prime to the residue characteristic,
`standardGeometricGrading` supplies a grading and `geometricDescent` supplies
its descent. Both are chosen using the first chart. Applying the two
geometric reductions to this same grading and descent gives reductions
`U` and `V` with a common target. The theorem
`Chart.Coordinates.exists_matches_of_reductions` then finds a fixer element
over the second field with the same action on leading terms at all depths.

If some denominator is divisible by the residue characteristic,
`nonTameImage_of_support` uses `nonTameSupport` and `ontoAtOrigin` over
each field. It moves to a nearby position with tame root values, preserving
the displacements along the support pairs of the graded actions, and
transfers the match back to the original position.

## Passing from actions to masses

`fixedGrade` and `liftGradeStatement` identify the ranges of the leading
term maps with the common grades. Using `matching` in both field orders
identifies the two images acting on these grades. By `fullFixerTopology`
and `kernelOpen` the image is finite. This is the common reduction
constructed by `commonReduction_of_pieces`.

Over each field `leviFixes` identifies the inverse image of the ambient
full fixer under the Levi map with the Levi full fixer. The theorem
`leviMass_of_commonReduction` uses this criterion and the induced Levi
transport to compare volumes along a finite subdivision from \(v_0\) to
\(v\). For each consecutive pair \(x,y\) the common reduction at \(x\)
computes the index \([K_x:K_x\cap K_y]\) of the intersection of the Levi
fixers. Reversing the pair computes the other index. Both indices agree
across the two fields, so the ratio of consecutive volumes agrees as well.
Starting with volume one on each side gives equality at \(v\).
