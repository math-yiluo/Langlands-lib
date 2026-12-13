# The insertion homotopy for the two compact Lie actions

This module derives the cochain comparison needed for the action on relative
cohomology in Wallach, *Real Reductive Groups I* (1988), §6.2. It adapts the
calculation in `Langlands.Representation.Archimedean.InvariantInsertionHomotopy`
to an endomorphism in place of a scalar, using only Lie algebra relativity.

## Insertion with operator coefficients

Given a Lie action $\pi$ of $L$ on $M$, choose a finite family $a_i\in L$ and
$b_i\in\operatorname{End}(M)$. The condition `IsInsertion` says that for every
$Y\in L$ and linear $g:L\to M$,
$$
 \sum_i [\pi(Y),b_i]g(a_i)=-\sum_i b_i g([Y,a_i]).
$$
Set $T=\sum_i b_i\pi(a_i)$. On a positive-degree alternating cochain let
$Hf(x)=\sum_i b_i f(a_i,x)$. The proof expands the Chevalley–Eilenberg
differential on tuples with an added first argument. The displayed condition
cancels the terms involving brackets with the inserted argument against the
commutators with $b_i$, giving $dHf+Hdf=T\circ f$ pointwise. Horizontality
is preserved directly. Applying the same condition to the equivariance
identity proves that $H$ preserves relative cochains.

Thus `IsInsertion.mem_relativeCoboundaries` shows that if $z$ and $T\circ z$
are relative cocycles, the latter is a coboundary. In positive degree its
primitive is $Hz$. In degree zero the cocycle condition gives
$\pi(a_i)z=0$ for every $i$, so $T\circ z=0$.

## Application to compact representative functions

Use the diagonal action $\pi$ of `ZuckermanCoefficientActions`. Fix
$X\in\mathfrak k$, let $a_i$ be a basis of $\mathfrak k$ with dual coordinates
$\ell_i$, and take $b_i$ to be multiplication at $k$ by
$\ell_i(\operatorname{Ad}(k)X)$. The compact adjoint module makes these
multipliers well defined. The product rule gives the commutator with
$\pi(Y)$ as multiplication by $-\ell_i([Y,\operatorname{Ad}(k)X])$.
Expanding the bracket in the basis proves `isInsertion_coordinate`.
Expanding $\operatorname{Ad}(k)X$ itself and applying
`twisted_sub_rightLie_apply` identifies $T$ with the difference of the
restricted twisted action and the right differential. Consequently, if $z$
and this difference applied to $z$ are relative cocycles, the latter is a
relative coboundary. This holds for every Lie subalgebra of $\mathfrak k$.
