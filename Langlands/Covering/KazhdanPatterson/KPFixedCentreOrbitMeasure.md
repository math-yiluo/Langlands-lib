# Projecting a measure onto a finite product of orbits

The factorization in `KPTraceCoverData.HasOrbitFactorization` uses one scalar for two different integrands. This module isolates the measure argument that makes the scalar independent of the test. The argument derives from uniqueness of invariant quotient measures and the product formula for compatible quotient measures.

Let $H_i$ be closed subgroups of a finite family of second countable locally compact Hausdorff groups $G_i$. Equip the groups and subgroups with two-sided Haar measures and write $\nu_i$ for compatible measures on the left quotients $H_i\backslash G_i$.

`HasKPOrbitProjection H μ p` requires a measurable map $p$ from a measure space $(X,\mu)$ to the product of these quotients. Inverse images of compact sets must have finite measure. Each simultaneous right translation by $(g_i)_i$ must lift to a measure-preserving map of $X$. For applications to orbital integrals one can take $\mu$ to be a restriction to a common support condition away from the displayed places.

`HasKPOrbitProjection.factor` gives a single $m\in\mathbb C$ such that for every family of measurable complex functions $F_i$ on the local quotients,

$$
\int_X \prod_i F_i(p(x)_i)\,d\mu(x)
= m\prod_i\int_{H_i\backslash G_i} F_i\,d\nu_i.
$$

The integrals use Lean's Bochner integral convention, with value zero for a nonintegrable function. The theorem does not assert integrability.

The proof uses `piLeftQuotientHomeomorph` to write the target as the left quotient by $\prod_i H_i$. On this quotient `exists_compatible_piLeftQuotient` supplies a compatible measure corresponding to the product of the $\nu_i$. The pushforward of $\mu$ is regular by finiteness on compact sets, and right invariant by the lifts of translations. If it is zero, take the scalar zero. Otherwise `exists_pos_smul_eq_of_rightInvariant_quotient` compares it with the compatible measure by a positive real scalar. Transport back to the product, change variables in the integral and apply `integral_fintype_prod_eq_prod`.
