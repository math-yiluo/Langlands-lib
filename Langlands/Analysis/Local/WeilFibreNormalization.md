# Level normalizations for Weil fibrations

The scalar projections for the similitude products in Kottwitz (1986), §4,
pp. 249–250 and Clozel (1990), §6.1, pp. 282–285 lead to two choices of
quotient measures. One projection acts on the whole group and its restriction
acts on the centralizer. The results here are general consequences of the
Weil formula and the open mapping theorem for locally compact groups.

`levelPositiveCompact` bundles a compact open subgroup with the proof that
its interior contains the identity. For a continuous surjection to an abelian
group, `exists_levelWeilProjection` uses this compact to normalize Haar on
the target. The source is second countable and locally compact, hence
σ-compact, and the target is Baire. The map is therefore open and
`exists_isWeilProjection` supplies a two-sided kernel measure giving the
prescribed quotient normalization.

`exists_imageWeilProjection` applies the result to the restriction to a closed
subgroup with closed image. The compact open subgroup in the image is its
intersection with the original target level. The kernel is the intersection
with the original kernel.

`exists_compatible_map_equiv` pushes a two-sided Haar measure forward along
a topological group isomorphism onto a closed subgroup, then invokes
`compatibleMeasureExists` for the quotient by this subgroup.
