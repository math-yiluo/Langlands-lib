# Lifting semisimplifications through intermediate extension

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.8.3 and 8.8.6, uses support to extend a comparison of semisimplifications from an open. This module gives a categorical argument with a condition on the original objects. It requires no exactness assumption on intermediate extension.

Let $J:C\to D$ be a functor between abelian categories admitting [open intermediate extension](../../Geometry/Perverse/OpenIntermediate.md) $I$. In particular there are adjoints $L\dashv J\dashv R$ with invertible unit for $L\dashv J$ and invertible counit for $J\dashv R$. The functor $J$ is exact. It is additive by preservation of finite limits. Also $I$ is additive. Indeed $JI$ is additive and faithful because it is isomorphic to the identity. Use fullness of $I$ to write $If+Ig=Iu$. Applying $J$ gives $JIu=JI(f+g)$, so $u=f+g$.

`CommonSemisimplification K K'` means there exists a single object related to both inputs by [semisimplification](../Counting/Semisimplification.md). Thus every additive isomorphism invariant on short exact sequences takes equal values on the two inputs. For objects with [no nonzero subquotient killed by restriction](Boundary.md), `commonSemisimplification_iff` proves that this relation holds exactly when it holds after restriction. One direction follows by exact restriction, since simple objects restrict to simple objects or zero.

## Lifting in the other direction

`lift_semisimplification` proves that if $K$ satisfies the subquotient condition and $S$ is a semisimplification of $JK$, then $IS$ is a semisimplification of $K$. In particular, a common choice on the open gives a common choice upstairs. Induct on the rules generating the semisimplification relation, allowing an isomorphism between the restricted object and the input at each step.

* The subquotient condition implies that $K$ is isomorphic to the intermediate extension of its restriction. For a zero restriction, $K$ is zero by the condition itself. For a simple restriction, simplicity follows because intermediate extension preserves simple objects. The isomorphism rule uses functoriality of $I$.
* Consider a short exact sequence $A\hookrightarrow JK\twoheadrightarrow B$. In `lift_short_exact`, take the image $M\hookrightarrow K$ of the adjoint map $LA\to K$. The comparison $A\to JLA\to JM$ is epic by invertibility of the unit and exactness of $J$. It is monic since its composite into $JK$ is the original inclusion. Now $J(K/M)\simeq B$ by the universal property of the cokernel, applied in both directions.
* The subquotient condition holds on $M$ by composition of monomorphisms. It holds on $K/M$ by pulling subobjects back along the quotient map, since the pullback of an epimorphism remains epic. Apply induction to the two ends. The split sequence defining the output on the open remains split under $I$ by additivity. This supplies the split sequence for the semisimplification of $K$.
