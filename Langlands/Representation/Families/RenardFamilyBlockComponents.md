# Bernstein components of coefficient families

Renard, *Représentations des groupes réductifs p-adiques*, French
edition of 9 July 2026, VI.10.7 Variant (printed p. 217 / PDF p. 223),
uses the nonzero Bernstein components of a \((G,B)\)-module. The
components and their central idempotents come from (VI.7.2.2), printed
pp. 183–184 / PDF pp. 189–190, and VI.7.4, printed p. 185 / PDF p. 191.
The source is `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

Given a decomposition of the underlying smooth complex category,
naturality of the central projector makes it linear over the
coefficient algebra. `coefficientBlockComponent` takes its actual
image as a coefficient-linear subrepresentation. The projection onto
its image exhibits that image as a retract, so it is flat if the
original coefficient module is flat. For the internal
direct sum, the images of the other projectors are in the kernel of
each given projector by orthogonality. Its own image meets that kernel
trivially by idempotence. The projectors have finite support on each
vector and sum to the identity, so their images span the whole family.

`bernsteinComponentSet_eq_nonzeroCoefficientComponents` specializes
to the actual standard-family Bernstein blocks under
`BernsteinDecompositionStatement`. The image at an index is nonzero
exactly when the underlying smooth representation has an irreducible
subquotient at that inertial class. In one direction, the projector
acts as identity on such a subquotient, and naturality transfers
vanishing to subquotients. In the other direction, a nonzero projected
vector gives a nonzero vector in the corresponding coproduct summand.
That summand has an irreducible subquotient by
`SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient`.
The coproduct injection splits, so the subquotient also occurs in the
ambient representation. The exact comparison uses the same
`bernsteinComponentSet` as the orbit-span formulation of the Variant.
