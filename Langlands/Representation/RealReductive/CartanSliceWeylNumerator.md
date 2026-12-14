# Alternating Weyl numerators on translated Cartan slices

Suppose the real points are full, the norm-one group is the whole group, and the Cartan is θ-stable. For the positive system of `CartanSliceRhoCover`, take an alternating expansion with scalar $c$ and a character $\eta$ of differential $\lambda$. At any lift $q=(b,z)$ define `sliceWeylCoefficient` at $w$ by

$$
z^{-1} c\,\epsilon_I(w) (w\eta)(q).
$$

Here the representative of the Weyl element acts by the lifted normalizer map. `sliceWeylRate` is its transported differential $w\lambda$. The theorem `cartanSliceNumerator_of_weylAlternatingExpansion` expresses the slice denominator times the character at $b\exp y$ as the sum of these coefficients times $\exp((w\lambda)(y))$ at every regular translate. The base point can lie in any component.

Since the norm-one group is full, $y$ comes from its Cartan Lie algebra. Translate the lift by the lifted exponential. Regularity makes every root character in the chosen positive system different from one, so the alternating identity applies. The denominator comparison gives the multiplier $z$. For each quotient representative the Weyl translate is composition with a homomorphism, and the transported differential evaluates the exponential factor. Cancelling $z$ yields the stated formula.
