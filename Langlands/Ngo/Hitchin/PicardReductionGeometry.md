# Descent from the smooth group of reductions

This module supplies geometric steps in the comparison of unframed and
rigidified Picard ranks in Ngô §§4.5.6 and 4.9. It works over an
algebraically closed field.

`PicardKernelComparison.uniform_dimension` treats a smooth group scheme.
Each connected component is open and smooth of constant relative
dimension. Choose a rational point on the component and translate it to
the identity. Invariance of local fibre dimension under the translation
and the open immersion identifies the component's dimension with the
local dimension at the identity. The dimensions therefore agree on the
component cover and smoothness of that relative dimension is local on
the source.

`PicardKernelComparison.of_finiteEtale` uses `picardKernelMaps` to obtain
extension of structure group and the map from the group of reductions to
its ordinary kernel. The assumed `FiniteEtalePicardReduction` applies
because both maps have the required effect on test families. Affineness
descends from the group of reductions by finite flat surjectivity.
Smoothness descends by smooth surjectivity. The preceding dimension
argument and the given proper neutral component complete the comparison.

`HasFramingProjection.ranks` pulls back a smooth projection of relative
dimension \(r\) along the identity to its kernel. Composing with the
étale map from the marked group preserves that dimension. Choose
Chevalley ranks for the smooth rigidified group and apply `framingRank`
to identify the abelian rank with the unframed abelian rank and the
affine rank with the unframed affine rank plus \(r\).
