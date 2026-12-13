# Descent over a splitting field

A finite set of algebra generators of the affine coordinate ring gives a finite set of values at a geometric point. Adjoining those values and taking a normal closure shows that the orbit map factors through a finite Galois group.

For a conjugator $c$ between rational points, $s(c)c^{-1}$ lies in the source centralizer. Equivariant split coordinates turn this into a tuple of multiplicative cocycles factoring through the group just constructed. The unit form of Hilbert 90 in `SimilitudeUnitHilbert` gives a tuple $a$ with $s(a)=s(c)c^{-1}a$ in centralizer coordinates. Thus $a^{-1}c$ is fixed over the splitting field and still conjugates the source to the target.

In `nonempty_similitudeFibreRepresentatives_of_split`, the kernel of restriction to the finite normal splitting field fixes exactly the tuples of units in that field. Their power classes and torsion of each positive order are finite by `PowerClassFinite.finiteAlgebra` and `PowerClassFinite.pi`. Applying `nonempty_similitudeFibreRepresentatives_of_descent` now gives the rational finiteness assertion for any predicate contained in the geometric orbit.
