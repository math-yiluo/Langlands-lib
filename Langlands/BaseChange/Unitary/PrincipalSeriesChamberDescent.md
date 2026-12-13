# Descent and extremal absolute parameters

This module supplies the reflection argument for placing spherical embeddings in the chamber of Labesse (1990, Propositions 8 and 9, pp. 525–528), and identifies the absolute parameters that can occur there in one Weyl orbit.

`RootData.HasReflectionDescent` requires each $w\ne 1$ to admit an index $i$ inverted by $w^{-1}$ for which the inversion set of $s_i$ is exactly $\{i\}$. `SimilitudeModel.hasReflectionDescent` proves this for all matrix root data of the full group with 2 invertible. The matrix chart gives a left descent at an elementary entry. The permutation representative of its reflection has the required singleton inversion set. Coroot identification and valuation equivariance identify its action on the lattice with that of the indexed reflection. Inversions depend only on this action.

## Extremality

Fix a regular positive cocharacter $\tau$. Suppose $\mu_\chi$ is nonnegative on the coroots of all reflections with singleton inversion set. `HasReflectionDescent.mu_le` proves

$$
\mu_\chi(w\tau)\leq\mu_\chi(\tau)
$$

and shows that equality forces $\mu_\chi(wt)=\mu_\chi(t)$ for every cocharacter $t$. Induct on the number of inversions. At a left descent, $s_iw$ has one fewer inversion by `inversions_mul_simple`. The change in the value on $\tau$ is $-\alpha_i(w\tau)\mu_\chi(\alpha_i^\vee)\geq0$. The root value is strictly negative. Equality forces the coroot pairing to vanish, so the change vanishes on all cocharacters. Apply the induction hypothesis.

Every singleton inversion is simple by `simple_of_inversions_nonempty`. Conversely, maximality on the full orbit of $\tau$ implies nonnegative pairings at the simple reflections by the reflection formula. This proves `antidominant_iff`. If two antidominant characters differ by $w$, applying maximality to the two characters in opposite directions gives equality. The equality criterion and the uniformizer formula imply that $w$ stabilizes the absolute value of the character, as stated in `absoluteStabilizer_of_antidominant`.

## Spherical embedding

`HasReflectionDescent.hasAntidominantEmbedding` assumes a spherical irreducible embedded in a principal series with a finite Weyl labelling of the Jacquet module of the irreducible. It also assumes a commutative torus, one-dimensional fixed lines in all principal series, the spherical $c$-function formula with representatives of every Weyl class, and a regular positive cocharacter. Maximize the parameter on that cocharacter over the finite set of embeddings' inducing characters. A negative pairing at a reflection with singleton inversion set would give another embedding with strictly larger value by `isSubrepresentation_translate` in `PrincipalSeriesChamber`. Thus `mu_le` applies, and `antidominant_iff` finishes the argument.
