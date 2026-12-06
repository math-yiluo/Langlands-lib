# Spreading finite étaleness in proper families

`etaleLocus` is the intersection of the smooth and formally unramified loci of
a morphism locally of finite presentation. The restriction of the morphism to
that open of its source is étale, by the flatness and formal unramifiedness
criterion for étaleness.

`exists_open_finiteEtale_of_baseChange` concerns a morphism `f : X ⟶ Z` of
schemes over a common base `B` that is locally of finite presentation, where
`X` is proper and `Z` separated over `B`. It assumes that the pullback of `f`
along a flat preimmersion `t : T ⟶ B` is étale. Then each point `s` of `T` has
an open neighbourhood `V` of `t s` in `B` such that the pullback of `f` along
any morphism `W ⟶ B` whose range lies in `V` is finite étale. The local finite
presentation of `f` on the original base is a hypothesis of the theorem; finite
presentation of the pulled-back morphism alone does not suffice.

The proof uses the stalk isomorphisms of a flat preimmersion and of its pullback
projections to place each point of the pulled-back source in the smooth locus of
the original morphism. The unramified locus commutes with base change. Thus the
open étale locus contains the entire fibre over the specified image point.
`exists_affine_baseOpen_preimage_le` uses universal closedness to find a base
open whose inverse image lies in that locus. The base-changed morphism over
this open is étale by the pullback criterion, and properness and local
quasi-finiteness imply finiteness.
