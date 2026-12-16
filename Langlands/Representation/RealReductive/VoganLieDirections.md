# A bounded shifted highest weight for imaginary parameters

Let $j:Q\to L$ be an injective map of finite dimensional complex Lie
algebras with $L$ of central radical. Fix a symmetric weight basis for
$j$ over a split Cartan $H$ in $Q$ and a real regular element $Y$ of
$H$. Write $b_a$ for the complementary weights. The condition
`ShiftBound Y μ` is

$$
 \operatorname{Re}((\mu+\rho_Y)(X)) \le
 \frac12 \sum_a \max(\operatorname{Re} b_a(X),0)
$$

for every $X\in H$ with $jX$ in the derived algebra and with all the
weights of $L$ real on $X$. Here $\rho_Y$ is half the sum of the roots
of $Q$ positive at $Y$.

`exists_shiftBound` supplies a highest vector satisfying this bound on
its weight for a nonzero representation of $L$ on a complex inner product
space. It assumes local finiteness on $Q$ and a unitary form there whose
conjugation preserves $H$ and negates $Y$. The center of the enveloping
algebra acts by a character admitting a Harish-Chandra parameter on a
split Cartan of $L$ satisfying `ImaginaryOnDerived`.

The proof supplies the hypotheses of `exists_bounded_of_symmetry`.
The permutations in `VoganLiePermutation` give the two Weyl symmetries
and the negation symmetry. To transport a grading direction under a root
reflection, subtract the root value times the coroot. This preserves the
derived condition since a coroot is a bracket, and reality follows by the
permutation of all weights. Closure induction gives the full Weyl action
on evaluations. Finally, if no weight were positive, negation symmetry
and reality would force every weight to vanish there. Thus the direction
would map into the center by the adjoint weight basis and into the
derived algebra by definition. These intersect trivially by
`isCompl_center_derived_of_radical_eq_center`, proving positivity away
from zero.
