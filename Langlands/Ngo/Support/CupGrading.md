# Cohomological degrees inside the cup algebra

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.5,
Proposition 7.5.1 (p. 122), considers the graded direct sum of compactly
supported cohomology of a projective scheme. `CupGradingStatement` is a
derived algebraic step for using this grading in products and pullbacks.

Let $X$ be separated of finite type over a field of positive characteristic
different from $\ell$. Give `cupRing ℓ X` a `PadicAlgCl ℓ`-algebra structure
with structure map `cupScalar ℓ X`. The predicate `IsCupGrading` specifies
subspaces $H_i$ by their elements. They are the images of
$\operatorname{Hom}(\mathbf 1,\mathbf 1[i])$ under the inclusions into the
direct sum over $i\in\mathbb Z$.

The statement asserts that these subspaces exist and form an internal
`GradedAlgebra` in Mathlib's sense. Thus they decompose the whole ring,
contain the unit in degree zero and multiply by adding degrees. Pullback
along any morphism from another such scheme carries $H_i$ into its degree
$i$ subspace whenever the latter family satisfies `IsCupGrading`.
For proper $X$ the degree $i$ subspace is linearly isomorphic to
`compactGroup ℓ X i`, with underlying map into the ring `compactIncl`.
The index of the subspace is the cohomological degree $i$, corresponding
to the summand placed by the shift $[-i]$ in the source.

This statement imposes no bounds on the nonzero degrees. In applications,
vanishing and the identification of degree zero require separate input.
