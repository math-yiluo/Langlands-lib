# Finite moments of translated kernel families

This module supplies an internal interpolation lemma for the ordinary level traces and finite transfer rows associated with Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, especially (6.6). Its purpose is to restrict the middle tests in the projected products of `LevelCorners`. The kernel hypotheses and the argument by duality are additional mathematical tools.

Let $G$ be a locally compact Hausdorff topological group with Borel Haar measure. Let $S$ be the complex span of compactly supported continuous kernels $k_i$ satisfying `KernelAlgebra`, so that $S$ separates points, is closed under pointwise multiplication and conjugation, and has an element nonzero at the identity. `Translated` requires that for each $x,i$ there be $b\in S$ with $b(xy)=k_i(y)$ for all $y$.

* `vanishes` extends the translate condition to all of $S$ by span induction. If a continuous scalar function pairs to zero against $S$, left invariance of Haar measure and `KernelAlgebra.vanishes_at_one` applied to its translates show that it vanishes everywhere.
* `moments` concerns a linear map $T$ given by $T(b)=\int b(y)F(y)\,dy$ for a continuous function into a finite-dimensional complex normed space. Every $T(b)$ is $T(f)$ for some $f\in S$. Otherwise a linear functional separating $T(b)$ from $T(S)$ would give a scalar function as above. That functional is continuous by finite dimensionality and commutes with the integral, contradicting separation.
* `match_operators` assumes second countability. Given a family of unitary classes $r_a$ and bounded finite-rank operators $A_a$ on their spaces, for any finite set of labels and any middle test $b$ there is **one** $f\in S$ satisfying

$$
 A_a r_a(f) A_a^* = A_a r_a(b) A_a^*
$$

for all selected labels, where $r_a(b)$ denotes integrated action. The proof applies `moments` to the images of bases of the ranges of the $A_a$. The continuous integrand in each coordinate is $A_a r_a(y) A_a^* e$ for one basis vector $e$, viewed in the corresponding range. Equality on these ranges suffices since $A_a^*$ kills their orthogonal complements. No irreducibility comparison between labels or uniform bound on the ranks is needed.
