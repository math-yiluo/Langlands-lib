# Transfer of simply connected normalizer cocycles

This is an internal cohomological formulation of the comparison needed for `FacetMaxTorusStatement`. For two chart groups, `Chart.PairedNormalizers` extracts the word and torus conditions in `Chart.PairedTransporters` for a single pair of points. The word uses roots in the subsystem. At each root the parameters of the lifts are tame and agree in valuation and graded reductions. The same requirements hold for the values of each character on the two torus factors.

`FacetNormalizerCocycleStatement` assumes the Waldspurger prime bound and rank bound, normalization by the same words and realization of the same transport. Choose simply connected derived covers on both sides. Start with a locally constant Galois cocycle on the first cover, trivial on the subgroup fixing the tame field. Write $z_\sigma$ for its projection to the chart group. The required stability condition sends every chart torus point $a$ back into the chart torus by
$$a \longmapsto z_\sigma \, \sigma(a) \, z_\sigma^{-1}.$$
The statement asks for a locally constant cocycle on the other cover, again trivial on the subgroup fixing the tame field. Whenever two Galois elements realize the same tame operator, their projected cocycle values must satisfy `PairedNormalizers`. Their inverses must satisfy it too, with a possibly different word.

The formulation comes from writing the projected coboundary of a conjugator as $g^{-1}\sigma(g)$. The stability condition then expresses Galois stability of the conjugated chart torus. The inverse condition anticipates replacing $g$ by $g^{-1}$ in the conjugated chart. Working on the covers allows local simply connected cohomology to enter separately from the transfer of cocycles.
