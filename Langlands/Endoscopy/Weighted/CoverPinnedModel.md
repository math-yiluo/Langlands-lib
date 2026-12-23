# The integral adjoint group with a prescribed projection and torus

For compact conjugation in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, p. 155, the adjoint model used on points must also
carry the torus used to detect the multiplier. These constructions relate
`CoverInnerAction` and `LiePinnedModel` through `CoverAdjointQuotient`.

Suppose the simply connected derived covering map extends between reductive
models. Given any generic adjoint quotient of the covering group,
`RationalLie.CoverLieMotion.exists_common` constructs an integral model of
its target and the two projections of `CommonAdjoint`. The composite on the
generic fibre equals the given map. The construction `commonOfQuotient`
takes a relative quotient of the original model with affine target,
uses `cover_quotient` on the composite, and identifies the generic target
by `coverQuotientIso`. The existence theorem applies this construction to
the quotient supplied by `relativeAdjointQuotientExistence`.
The generic identification is part of the constructed integral model.

Suppose a torus with reductive model maps integrally into the resulting
model and its generic map factors through the pinned torus via an isogeny.
`LiePinnedModel.of_isogeny` constructs a closed relative torus with this
pinned generic fibre. Commutativity extends from the generic fibre, so the
source model is a relative torus. The relative torus image factorization
gives a closed torus in the integral group. On generic fibres the pinned
torus lies in this image by faithfully flat descent along the isogeny.
Maximality makes this inclusion invertible.

`DiagramPinned.maximal_ground` descends maximality from the splitting field.
`DiagramAdjointMap.isogeny_torus` then applies the restriction of isogenies
to maximal tori to the square of the pinned diagram.
