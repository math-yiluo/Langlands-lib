# Vanishing of intertwining maps into products with a cuspidal left factor

This module turns the left reducedness of the highest left cuspidal derivative lemma
(`Classification.LeftCuspidalDerivative.LeftReduced`, module `LeftCuspidalDerivativeStatement`)
into a vanishing criterion for intertwining maps. It also records how the inverse-transpose
pullback `θ = hermitianItPullback F T` (module `InverseTransposeHelpers`) interacts with this
criterion. With `θ`, statements about left ends of representations become statements about
right ends. This is how the right-end argument of Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, §I.6.2, assertion (5), printed pp. 620–621, is obtained from the left derivative
lemma alone.

## The criterion

`eq_zero_of_leftReduced`: let `A` be an actual supercuspidal representation of `GL_d(F)`. Let
`X` be a representation of `GL_m(F)` of finite length that is left `A`-reduced. Let `Y` embed
into `A × σ` (the binary normalized product `T.binaryNormalizedProductFunctor d k` of `A.obj`
and some `σ`, transported to rank `m`). Then every intertwining map `g : X → Y` is zero.

Proof, as implemented. Suppose `g x ≠ 0`. The image `I = SmoothRep.image (ofHom g)` is a
nonzero quotient of `X`, so it is a subquotient (`SmoothRep.isSubquotient_iff_exists`) and has
finite length (`hasFiniteLength_of_isSubquotient`). Hence `I` has an irreducible
subrepresentation `Z` (`SegmentHeadSupport.exists_irreducible_subrepresentation`). `Z` is a
subquotient of `X` (`isSubquotient_trans'`). Composing `Z ↪ I ↪ Y` with the embedding of `Y`
puts `Z` into `A × σ`, which contradicts left reducedness.

## Inverse transpose

* `itPullbackHom`, `itPullbackMap`, `itPullbackIso`: `θ` acts on intertwining maps,
  morphisms and isomorphisms, keeping the linear maps.
* `itPullback_castRank`: `θ` commutes with the literal rank transport `T.castRank`.
* `LeftReducedHomVanishing.CastIso.itPullback`, `LeftReducedHomVanishing.Embeds.itPullback`:
  `θ` preserves the relations `CastIso` and `Embeds` of the module
  `MoeglinWaldspurgerCastCalculus` (isomorphism and embedding up to rank transport).
* `binary_reverse_rankCast`, `normalizedProduct_rankCast_obj`: the reversed binary shape
  `(a, b)` is the binary shape `(b, a)` after rank transport, and a product over a transported
  shape is the transported product.
* `castIso_itPullback_binary`: for positive ranks, `θ(P × Q) ≅ θQ × θP` up to rank transport.
  This is `hermitianItPullbackProductIso`: inverse transpose reverses the blocks of a normalized
  product.
* `nonempty_itPullback_iso_contragredient`: for an irreducible admissible representation of
  `GL_N(F)`, `N > 0`, `θA` is isomorphic to the smooth dual (Gelfand–Kazhdan,
  `hermitianGelfandKazhdanEquiv`).
* `nonempty_itPullback_iso_dualRep`: the same for an actual supercuspidal representation `A`.
  Here the smooth dual is the representative `CuspidalProductContragredient.dualRep T A` of the
  dual cuspidal datum.

## The criterion through inverse transpose

`eq_zero_of_leftReduced_itPullback`: if `θX` has finite length and is left `A`-reduced, and `θY`
embeds into `A × σ` up to rank transport (`Embeds`), then every intertwining map `X → Y` is
zero. The map `g` is also an intertwining map `θX → θY` with the same linear map
(`itPullbackHom`), and `eq_zero_of_leftReduced` applies to it.
