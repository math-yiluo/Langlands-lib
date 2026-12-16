# The Hitchin base on families of schemes

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 56 and §4.2.3, pp. 57–58, defines the base by its values on all
schemes over the ground field. The evaluation map occurs in §4.5 on p. 60.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The construction takes a scheme `B`, an `X : Over B` and a `C : Over X.left`.
In the paper `B` is the spectrum of the finite field, `X` is the smooth proper
geometrically connected curve and `C` is the twist of the characteristic
quotient by the frame torsor of the line bundle `D`. Taking sections itself
uses no field, degree, smoothness or square-root hypothesis.

For a scheme `S` over `B`, `family X S` is the pullback `S ×_B X` with its
second projection. This reverses the order of the factors in the paper.
`Parameter X C S` is the type of morphisms from this product to `C` over `X`.
Equivalently, such a morphism gives a section of the pullback of `C` to the
product, by pairing it with the identity there. The groupoid of maps to a
scheme is discrete, so `base X C` takes values in types. Its values use the
same universe lift as `AlgebraicSpace.schemeYoneda`. The equivalence
`parameterEquiv` removes this lift. Restriction along a test morphism is
precomposition with the induced morphism of products, and `baseMap` acts by
postcomposition with a morphism of coefficient schemes.

`baseSheaf` uses the fppf sheaf represented by `C` on the slice over `X` and
pushes it forward by the continuous pullback functor of the slice sites.
Its underlying presheaf is definitionally `base X C`. This is the sheaf
construction of Weil restriction along `X → B`.

Given an isomorphism `e` representing this presheaf by a scheme `A` over
`B`, `evaluation` applies it to the identity of `A`. Naturality identifies
the pullback along any `S → A` with the section assigned by `e`.
`classify` applies its inverse to a section. The two inverse identities
follow by evaluating the inverse identities of `e` on sections and on maps
into `A`. These constructions do not assert existence of a representing
scheme or construct the twisted coefficient scheme.
