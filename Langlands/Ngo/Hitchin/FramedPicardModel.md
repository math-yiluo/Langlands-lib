# Rigidification from the unframed Picard scheme

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), introduces a trivialization at a fixed mark
and asserts smooth representability over the open with regular semisimple
value there. This module proves a conditional construction on one marked
geometric fibre. It makes no assertion about representability over that open.

Let the coefficient group be smooth, affine and commutative. Fix a parameter
with values in an algebraically closed field and a mark over that field.
`rigidified_of_unframed` assumes the following data on this fibre.

* `UnframedPicardRepresentation` gives a smooth commutative group scheme
  classifying the unframed torsor classes fppf locally, compatibly with products.
* `SectionsEmbedInFiniteEtale` embeds the group functor of global sections
  of the pulled back centralizer naturally in a finite étale group scheme.
* Evaluation at the mark is injective on sections after every test change.

The result is existence of a `RigidifiedRepresentation`. It represents
framed classes on all tests by a smooth commutative group scheme, with
multiplication coming from contracted products and at most one morphism
between any two framed torsors in a fibre.

## Argument

`Framing.frameKernelQuotient_nonempty` constructs a smooth affine group
from changes of frame modulo sections. With any such `FrameKernelQuotient`,
`liftIso` identifies its pullback with the presheaf of lifts over a test
admitting a lift. A point of the group multiplies the given lift by its
kernel class. Cancellation and injectivity of `point` give injectivity.
For surjectivity, divide a second lift by the given one. The projection of
this ratio is the identity, so `exists_point_iff` supplies the desired
point. Naturality follows from restriction of products and `point_natural`.

These local models are smooth, affine and surjective. The framed classes
form an fppf sheaf by `rigidifiedClasses_isSheaf` and the projection is
locally surjective by `classProjection_locallySurjective`.
`PicardLifts.smooth_representation` descends the local models and composes
with the smooth structure map of the unframed scheme. Finally
`RigidifiedRepresentation.ofScheme` transfers the group law and uses
injectivity of marked evaluation for uniqueness of morphisms.
