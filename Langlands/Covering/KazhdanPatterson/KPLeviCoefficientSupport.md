# Support for descent of rational Levi coefficients

Mezo, *Comparisons of general linear groups and their metaplectic coverings I*,
§9, p. 132, uses the factor $i^M(S,\sigma)$ in (29). Its conditions are
ellipticity in the Levi and the existence of integral conjugates away from $S$.
`KPLeviClass.CoefficientSupport` uses a polynomial formulation for the blocks.
It requires each semisimple block of the rational element to be primary and
its local orbit to meet the integral group at each finite place outside $S$.
For a semisimple block the polynomial algebra is a product of fields, so
the unit or nilpotent condition expresses the single-field case. This module
works directly with `KPPrimary` and the local orbit condition. It does not
identify these conditions with a separate definition of ellipticity or derive
the coefficient formula from a trace formula.

`kpPrimary_semisimple_iff` uses functoriality of Jordan decomposition under
polynomial evaluation. Each polynomial in a block differs from its semisimple
part by a commuting nilpotent. Adding this nilpotent preserves both units and
nilpotents. The converse uses polynomial dependence of the semisimple part.
`kpSemisimplePart_intertwines` gives equivariance under conjugation, and
`CoefficientSupport.congr` proves invariance on rational Levi classes.

`kpIntegralConjugate_pow_iff` applies the lattice construction of
`GeneralLinearGroup.exists_conj_mem_integralSubgroup_of_pow` to a conjugate
of the original matrix. The conjugator can change when passing to a root.
Applying this result over the valuation rings of the finite completions and
using compatibility of the Jordan decomposition with powers gives
`coefficientSupport_pow_iff` for every primary Levi element and every positive
exponent. The hypothesis concerns the blocks before taking the power.
