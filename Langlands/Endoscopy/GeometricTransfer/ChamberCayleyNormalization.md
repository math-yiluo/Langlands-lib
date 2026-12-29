# Discriminant normalization of ordinary Cartan rows

Mœglin–Waldspurger, vol. 1, I.2.4, p. 34 use the positive square root of the
absolute discriminant in orbital integrals. The local chamber calculation in
I.5.2, proof of (3), pp. 122–123 uses derivatives on the regular parts of
Cartans. This module compares two normalizations in the ordinary group case
of `Cayley.Source`. The character is trivial and the integration domain is
the left quotient of $^0G$ by the Cartan subgroup with measure $\nu$.

`normalized` multiplies the Cartan orbital integral by
$|D(h)|^{1/2}$ for the ambient Weyl discriminant. `change_normalized`
compares two compatible measures by the quotient of the Haar scalars on
$^0G$ and on the Cartan. Positive roots and lifts do not occur in this
formula.

Suppose first that the positive system is adapted to a split direction.
Write $z$ for the second coordinate of a regular lift and $d$ for the
product of the imaginary denominator factors. Let $w$ be the second
coordinate of a lift over the same Cartan element for the imaginary roots
alone. The positive square root $s$ of the norm of the complementary
character satisfies $|z|=|w|s$. The identity `invariantIntegral_adapted_phase`
expresses the invariant integral as

$$
  \frac{z}{ws}\,wd\,\frac{|\Delta|}{|wd|}\,O_\nu(f,h).
$$

Here $\Delta$ is the full Weyl denominator. Cancelling $w$ and using the
norm identity and $|\Delta|=|D(h)|^{1/2}$ proves `invariant_eq_phase_mul`.
The remaining phase is $zd/|zd|$.

For arbitrary positive roots, `exists_normalization` chooses an adapted
system, transfers the lift and uses `change_sector`. The adapted phase is
constant on a sufficiently small part of that imaginary sector by
`ChamberCayleyPhase`. The change of invariant integral contributes the
constant nonzero factor `ratio`. Inverting their product gives a single
scalar for every test on all sufficiently small regular directions in the
original sector. `normalizedRows` therefore only requires the test map,
its continuity, and the evaluation formula using the positive discriminant
normalization. The comparison concerns ordinary Cartan integrals. Twisted
centralizers and the component index in transfer are outside this formula.
