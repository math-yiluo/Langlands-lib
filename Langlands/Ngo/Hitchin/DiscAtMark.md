# Direct pullbacks of three modifications at a mark

This is a restriction calculation for the local action in the product
formula of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15.1,
pp. 84–86. It works with a category `T` presented by an equivalence `e`
with quotient objects for a group `G` acting on `Z` over the family curve.
A second group `H` supplies the torsors, and a functor `t` translates
objects of `T` by those torsors. The indexed gluing equivalence for `T`
is the composite of `e` with gluing for quotient objects.

`DiscProduct.AtMark` records a torsor `B` and an object `Q` with frames
on the complement and three identifications over an individual disc.
They identify the given modifications with the direct restrictions of
`B`, `Q` and `t(B,Q)`. The last frame is the value of the framed action
on the input frames. These are isomorphisms of structured arrows, so
include the compatibility on the puncture.

`markFrames`, `markTorsor` and `markPair` express the frame action and
individual modifications using the direct restriction functors. For an
indexed comparison of a pair, `markPairIso` composes it with `pairDisc`
after applying the presentation functor. `atMark` takes a simultaneous
indexed realization `FramedAction.Components`, keeps the same global
objects and open frames, and composes its three comparisons with
`torsorDisc` and two instances of `markPairIso`. The calculation uses
the given functor and frame action without imposing a group law on `t`.
