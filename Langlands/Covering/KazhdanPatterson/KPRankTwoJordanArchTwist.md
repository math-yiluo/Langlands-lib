# Local triviality of the Jordan multiplier

`jordanArchTwist` restricts the covering Jordan character for a rational scalar $a$ to idèles supported at an infinite place $w$. If the component of $a$ at $w$ is an $n$th power, `jordanArchTwist_of_power` proves that this restriction is trivial.

The determinant formula for the scalar commutator permits the diagonal matrix with entries $1$ and the inserted idèle as representative. Lift it and the rational scalar to the restricted product. Away from $w$ the diagonal representative is the identity after projection, so its lifts are central. At $w$, any lift of the scalar is a coefficient times the canonical lift of a scalar power. Both are central by the central extension property and `scalarPowerLift_mem_center`, since the coefficient group has exponent dividing $n$. Thus the two lifts commute everywhere, and their images in the global cover commute. The defining commutator criterion gives the result.
