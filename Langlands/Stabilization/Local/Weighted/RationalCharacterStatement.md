# Germ identities for rational characters

`RationalCharacterLaws` states the local calculation underlying
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, end of II.1.8, pp. 208–209, and the comparison of singularities
in the proof of II.1.9(4), pp. 210–211.

On a split torus over a characteristic-zero non-archimedean local field,
`rationalEval` tends to one at the identity, takes sums of characters
to products there as germs, and agrees there with `LogGerm.eval` for
integral coefficients. For each fixed rational character $\chi$ and
scalar $q\in\mathbb Q$ the last two identities are

$$
b_\chi(t)=|2\langle\chi,\log t\rangle|_F,\qquad
b_{q\chi}(t)=|q|_F b_\chi(t),
\quad b_\chi(t)=|\chi(t)-\chi(t)^{-1}|_F.
$$

The neighborhood can depend on the characters and scalar. These
are identities of the bases even on their vanishing sets. Indeed,
exponentiation is locally multiplicative in the additive parameter
and preserves distances near zero. Apply it to the pair of arguments
$\pm\langle\chi,\log t\rangle$ and then use linearity. The factor
$|q|_F$ uses the residue normalization, including for scalars whose
numerator or denominator is divisible by the residue characteristic.
For nonzero $q$ this gives the precise constant relating the two
singularities in II.1.9.
