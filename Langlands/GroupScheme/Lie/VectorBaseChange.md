# Base change and the adjoint action of the affine Lie scheme

For a morphism of schemes $b:T\to S$, `pullAction` maps a left action
through the monoidal pullback functor. `PullEquivariant` compares an
action on $Y/T$ with this pullback along an isomorphism $Y\simeq b^*X$.
It requires the action square on points of every scheme over $T$.

Let $k\to K$ be any commutative ring extension and $G$ affine over
$\operatorname{Spec}k$. Write $b$ for its base map and $G_K=b^*G$.
`IsVectorBaseChange` prescribes the first projection of a comparison
$\operatorname{Lie}(G_K)\simeq b^*\operatorname{Lie}(G)$ on affine tests.
Over each tower $k\to K\to A$ it sends a kernel element to the point
specified by `kernelBaseChangeLinearEquiv k K G A`.

`VectorBaseChangeStatement` asserts existence and uniqueness of an
isomorphism with this formula. It intertwines multiplication by $c\in k$
with multiplication by its image in $K$ and is equivariant for the adjoint
actions of any two `VectorActions` packages for $G$ and $G_K$.
This module states the result without proving it.

## Mathematical origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1, pp. 8–9, uses the affine Lie space, its algebra of
regular functions and scalar dilations for a split reductive group over a
field. See also §1.3.3, p. 11, for the Lie scheme of a twisted group, and
§2.1, p. 29, for the adjoint stabilizers. The source is
`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

This arbitrary-ring comparison is derived from the kernel comparison of
`Lie.BaseChange`, the point description in `Lie.VectorScheme` and the
action and scalar formulas of `Lie.VectorAction` and `Lie.VectorMap`.
It uses `MonoidalActionMap.mappedModObj` to express the pullback action.
