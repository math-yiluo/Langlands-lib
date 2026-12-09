# Generic restriction of the full tame coefficient covers

`cmIntegralTraitFullGenericCoverComparison` maps the rational Harris coefficient
cover diagram to the inverse image of the full tame coefficient cover diagram
along the generic inclusion. The rational deck groups act through the tame
residual group comparison. At each index the full rational coefficient level is
the product of its tame projection and the fixed hyperspecial level.

The morphism uses `cmIntegralTraitNormalTorsor_genericComparison` at each product
level. The map to the first coordinate of the pullback is the generic inclusion
at that level, after the identification of levels, as recorded by
`cmIntegralTraitFullGenericCoverComparison_fst`. The first coordinate of the
transition square follows from naturality of the generic inclusions. The second
coordinate follows from the structure maps of the rational covers.
