# A generic line for a fixed lattice

This auxiliary result for Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.2.3, pp. 499–502, uses a line
to distinguish the hyperplanes in the proof on pp. 500–501.

If $\beta=r\alpha$ with $\alpha$ a member of a basis of the lattice
and $\beta$ in the lattice, express $\beta$ as an integral combination
of that basis. Uniqueness over the reals shows $r$ is the corresponding
integer coefficient. When $\beta$ too belongs to a basis of the same
lattice the reciprocal is also integral. Thus $r=\pm1$, as proved in
`signed_of_proportional`.

The `rootForm` of $\alpha$ is its linear functional in the chosen
coordinates, including the common scale. `exists_direction` selects
$W$ outside all the root hyperplanes by finite subspace avoidance.
Divide each functional by its value on $W$ and apply the same avoidance
argument to the nonzero pairwise differences. This gives an origin $H$
at which different normalized forms have different values. The negatives
of these values are exactly the zeros of the forms on $H+tW$.

`exists_separating_line` concludes that the zeros are distinct within
each permitted list, by linear independence. Across all lists of one
class, coincident zeros imply equality up to sign by the integral
coefficient argument. This justifies assigning a value at a zero using
any sign-invariant function of the corresponding root.
