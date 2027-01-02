# Combining the two maps

`of_matrix` reduces `AuxiliaryDualFibreStatement` to `Rigidity` and
`PinnedExtension`. The common group scheme is `AuxiliaryFibreProduct.fibre`
with its specified product kernel. It is quasi-split by `zExtensionQuasiSplit`
from the quasi-split original group. Thus `projection` supplies the initial
matrix model, the inclusion from the original dual group, and a central
projection killing this inclusion. Choose its normalized splitting once and
apply `branch` to the pullback square in both orders.

The common model must exhibit five torus formulas. One displays the original
inclusion unchanged. Two display the conjugations of the inclusions from the
intermediate groups, and two display conjugations of the chosen splitting.
`realize_list` realizes them simultaneously, and `splitting_coordinate`
identifies both conjugated sections as splittings. The first normalized
splitting suffices for `rechartProjection` to retain the same central map.
This also preserves normalization for the second splitting.

On the original identity fibre, both composites equal the fixed inclusion.
This gives agreement by `original_surj`, the composite torus formula by
`MatrixInclusion.on_torus`, and generation with the centre by
`MatrixInclusion.generate`. Finally `commonOfOnTori` gives the compatible
lifts and the two required formulas on the kernel tori.
