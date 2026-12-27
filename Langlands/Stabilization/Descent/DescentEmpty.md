# Vanishing for the empty rational fibre

`DescentEmptyStatement` assembles the calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 857–868. It is a conditional form of the proposition on p. 857. Its first two conclusions about the character are the inputs used in `DescentAverageStatement`.

## Parameters and local conditions

The relative group $Q$ is `D.H0` for the two-term complex presented with trivial left term. Its subgroup $Q_0$ is the join of the images of $q_1,q_2,q_3$. The parameterization, annihilator criterion and perturbation data of `DescentRatioStatement` use this same group. When the finite index set $J$ is inhabited, a good adelic family representing the class $q$ is given. The local level, transport and adelic representative hypotheses are those in `DescentAdjustmentStatement`.

The type `F` indexes global descent classes. The set `target i` imposes the prescribed orbit at places in the finite set and the unramified condition outside it. `DescentEmpty.fibre` requires all these conditions at once. `LocalConditions` records the passage from a geometric conjugator with fixed conjugate and inner comparison to a single global class. At any place where the conjugator lies in the prescribed double orbit, the class must meet that local condition.

## Inputs for the first image

For a good representative in the first image, `FirstImage` supplies the two lifted cycles of the same class, the torus presentation, and `Geometry` for corrections satisfying (10). The latter asks for covering groups, the two pointed cohomology principles, Weyl comparison data for (11), the geometric conjugation and local decompositions, and the passage to global classes just described. These are explicit geometric and arithmetic inputs. In particular the construction of the Weyl lift and realization of these data for number-field groups are outside this statement.

The cochain $\beta$ of `FirstImage` has values in the ambient covering torus. In `Geometry`, `W.Laws` supplies the lift in the independent centralizer torus of p. 864 with pushforward $\beta$. Its differential is geometric in that original torus by the relative cocycle hypothesis on p. 866. The comparison uses this hypothesis before pushforward, allowing the torus map to have a kernel.

## Conclusions

The seven component premises are `DescentRootsStatement`, `DescentRatioStatement`, `DescentAdjustmentStatement`, `DescentGaugeStatement`, `DescentWeylComparisonStatement`, `DescentPrimitiveStatement` and `DescentOrbitStatement`. Together they yield the character $\chi(p)=\langle q,p\rangle$ on the homogeneous subgroup, the reindexing with quotient $\chi(p)^{-1}$ for every base index, and existence of an element of the rational fibre when $J$ is inhabited and $\chi$ is trivial. Consequently an empty rational fibre implies

$$\sum_{j\in J}\delta_j[d_V]=0.$$

This includes the case of an empty index set.
