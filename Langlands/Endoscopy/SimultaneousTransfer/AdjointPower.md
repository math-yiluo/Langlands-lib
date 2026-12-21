# Powers of twisted conjugation and the moving determinant

This module derives nonvanishing for the [orbital normalization](AlgebraicOrbit.md)
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.1.1, pp. 2–3, I.1.3, p. 5, and I.2.4, pp. 34–35.
For a connected reductive group over a field of characteristic zero, let
$\theta$ have finite geometric outer order and let $p\theta$ be twisted
semisimple. With $A$ the differential of $\sigma=\operatorname{Int}(p)\theta$,
`TwistedSemisimple.movingDet_ne_zero` proves
$$
\det(1-A\mid\mathfrak g/\ker(1-A))\ne 0 .
$$
We use the affine and finite type hypotheses in `AlgebraicOrbit` to form
the differential and finite-dimensional determinant.

`adjointPower θ p n` is the group scheme automorphism $\sigma^n$.
Iteration introduces only an inner factor in front of $\theta^n$, so for
some $n>0$ the automorphism $\sigma^n$ becomes inner over the algebraic
closure. The same geometric Borel pair is preserved by every iterate,
by iterating the two restriction identities. Differentiation on dual
numbers gives $A^n$. Thus the [geometrically inner case](AuxiliaryProjection.md)
applies to $\sigma^n$ at the identity point.

If $y=(1-A)x$ is fixed by $A$, induction gives $(1-A^n)x=ny$.
This vector is fixed by $A^n$, so the inner case gives $ny=0$.
Characteristic zero implies $y=0$, proving injectivity of the displacement
on the quotient. This step only needs the absence of a nontrivial Jordan
block for the eigenvalue one of $A^n$.

Over a nonarchimedean local field, the positive square root of the normalized
absolute value is therefore nonzero. `Source.discriminant_ne_zero` specializes
this to regular source points. `Auxiliary.discriminant_ne_zero` applies
semisimplicity under projection and geometric innerness downstairs to the
image of each regular auxiliary point.
