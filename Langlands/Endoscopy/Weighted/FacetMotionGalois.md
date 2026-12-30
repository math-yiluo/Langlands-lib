# Galois transport with two shifts

This module extends the corrected action at the origin to a pair of positions
$v,w$ for which the displacement $d=w-v$ is fixed by transport. It uses the
same split chart $S$ in the two residue groups. Both positions are tame on the
whole character lattice. A `FullShift` has the chosen powers of the uniformizer
as values on every character. Multiplicativity of these powers defines a
homomorphism on the lattice, which gives the required point of the split torus.

For a tame operator $\tau$, `SplitChart.exists_tame_action` uses its realization
at $v$ to compose the action on coefficients with an inner and a pinned
automorphism. This gives a homomorphism $\Phi$ on geometric points. Naturality
of the adjoint action and the rationality of the split chart give its effect on
adjoint coordinates. The effect on the torus follows by evaluating characters.
The integral Galois comparison at the origin then identifies this map with the
reduction of Galois transport corrected by the source shift.

Write $a,b$ for the embedded shifts at $v,w$ and $c_u=u\sigma(u)^{-1}$ for
the correction associated with $u$. For $x=bga^{-1}$ one has

$$ b\sigma(g)a^{-1}=(c_b c_a^{-1})\,c_a\sigma(x)c_a^{-1}. $$

At a character $\tau\chi$, the first factor has value the ratio of the chosen
power at $d(\chi)$ to its Galois translate, since $d(\tau\chi)=d(\chi)$.
This ratio is integral and reduces to the multiplier of $\tau$ at $-d(\chi)$.
Thus `exists_correction_ratio` gives a torus point $\zeta$ of the special
fibre determined by these values. By `shiftedFibre_smul`, if $x$ reduces
to $z$ then the translate on the left reduces to $S(\zeta)\Phi(z)$.

For a Galois element of the second field choose a tame operator it realizes
and realize that same operator over the first field. A rational point in the
first fibre forces $S(\zeta)\Phi(z)=z$ by uniqueness of reduction. The torus
point is the same over the second field by separation by characters. This proves
`shiftedFibre_galois`, the stability of the second fibre under Galois action.
