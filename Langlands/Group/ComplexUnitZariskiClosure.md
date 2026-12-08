# Zariski closures of subgroups of complex units

For a subgroup of the units of a finite-dimensional complex algebra, take the
common zero set of its vanishing ideal in the coordinates of a finite basis,
restricted to units. Left and right multiplication are linear substitutions in
these coordinates. This gives closure under multiplication. For a unit in the
zero set, left translation by successive powers gives a descending sequence of
closed loci whose vanishing ideals stabilize by Noetherianity. Cancelling a
power of the unit then puts its inverse in the zero set.

If any two elements of the original set are joined by an entire curve whose
real slice is in the set, its vanishing ideal is prime. For a product of two
polynomials that vanishes on the set, start the curve at a point where the first
factor is nonzero. The second factor vanishes on a real interval along the
curve and hence at its other endpoint by the complex identity principle.

Polynomial evaluation is continuous in the norm topology. For a prime
vanishing ideal, quotient the coordinate ring by that ideal and invert the
determinant of left multiplication. This determinant is nonzero at the
identity. The resulting finite-type complex domain has connected complex
points by `AlgPoint.connectedSpace_of_complexDomain`. Evaluation on the
coordinate variables gives a continuous surjection from those points to the
subgroup of units, which proves its connectedness.
