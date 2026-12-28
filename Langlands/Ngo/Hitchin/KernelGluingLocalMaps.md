# Canonical frames under isomorphisms and products

This module records three consequences of `frameHom_eq` from [KernelGluingLocal](KernelGluingLocal.md). In each case $j$ is invertible on the punctured disc, so a section there is the canonical frame precisely when its image under the map of the pair is the unit.

* For `discFramed_rel_of_iso`, transport a pair isomorphism along the group comparison. Its compatibility with the maps of the two pairs makes it carry the first canonical frame to the second. Hence the framed torsors represent the same class.
* For `discFramed_product`, pull back the contracted product and the torsor morphism supplied by `IsKernelProduct`, then change the group along the disc comparison. The section of the product is the image of the two input frames. The identity `TwistBaseChange.point_binary` evaluates the pulled back binary map on these sections. By the defining product equality and `point_frame`, their image in the target group is $1\cdot1=1$. Uniqueness gives a framed morphism to the restriction of the specified product pair.
* For `rel_discFramed_of_along`, suppose a framed torsor comes with the equivariant comparison and the projected frame condition of [IsDiscReduction](PicardDiscReduction.md). The comparison of groups is an isomorphism. `homOfAlong` and cancellation of the two changes of group give a torsor morphism to the canonical restriction. The projected condition implies the unit condition by the pullback projections. The morphism thus preserves frames.

The third result identifies any witness of a local reduction with the canonical class and allows a transported witness to prove naturality.
