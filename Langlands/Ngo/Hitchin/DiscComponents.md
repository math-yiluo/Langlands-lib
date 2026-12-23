# Simultaneous gluing of a pair, a torsor and their translate

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15.1,
pp. 84–86, uses local modifications and the Picard action in the product
formula. This module records a consequence of transporting a framed action
through the gluing equivalences. It concerns the action on the modification
groupoids before passing to any reduction.

For two patching equivalences with the same index type,
`DiscProduct.FramedAction.Components` relates three tuples to two global
objects `R` and `Q` with frames `g` and `f` on the open. At each index
it supplies three isomorphisms in the categories of modifications.
The first and second compare the input tuples with the framed restrictions
of `R` and `Q`. The third compares the output tuple with the restriction
of the global translate, framed by `B.identify R Q f g`. All indices use
the same global objects and the same two frames.

`components` takes the glued objects with the inverse gluing comparisons
as frames. Its first two isomorphisms come from `DiscFrames.glueDisc`.
The third is `FramedAction.actDisc`. The version `componentsFor` obtains
the open reference objects by restricting global ones.

`DiscProduct.actionComponents` applies this construction to a centralizer
torsor tuple `L`, a Higgs modification tuple `M` and their image under
`localAction`. It takes an arbitrary `PairFrames` structure. The global
action here is `picardAction`, and the reference objects are the trivial
torsor and the given Higgs pair. The comparison retains the puncture
identifications in the indexed gluing description.
