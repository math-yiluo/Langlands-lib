# A common growth exponent for fixed-level inducing sections

The spherical majorant for the Kazhdan–Patterson inducing character of real
exponent \(l\) bounds a section by a constant times the Iwasawa weight of
exponent \(l+\rho\). The right-translation bound for that weight, applied at
the identity, bounds it by a constant times a power of the adelic matrix
height. `kpSectionGrowthExponent` selects such an exponent. Every
archimedean enveloping derivative satisfies the same inducing laws, so
`kpEisensteinSections_uniformModerateGrowth` applies the majorant to each
derivative with this one exponent. Its constants may depend on the section
and on the derivative.

At positive rank the matrix height is the norm of the standard
representation times the fixed archimedean dimension factor.
`kpFixedLevelSectionSpace.ofSection` absorbs that factor into the constants
and uses `plotSmoothGeneralLinearEquiv` to transport the smooth slices and
their derivatives to the group scheme. A section invariant under the
prescribed right level thus belongs to the fixed-level model at the common
exponent. Its underlying function is the given section by
`kpFixedLevelSectionSpace.toLinearMap_ofSection`.
