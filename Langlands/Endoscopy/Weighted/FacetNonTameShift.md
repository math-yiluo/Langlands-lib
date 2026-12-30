# Shifting a rational position over the separable closure

The shift used for support calculations only prescribes valuations. For a rational toral point $v$, [`Chart.ValuationShift`](FacetValuationShift.md) asks for a point $h$ in the geometric torus such that each root character $a$ has value of valuation $v(a)$. The normalization of the residue of the character plays no role here. This weakens the specification of a shift in `FacetOriginReduction` and permits denominators divisible by the residue characteristic.

Write $K$ for the separable closure and $\nu$ for the additive valuation with $\nu(\pi)=1$. For every positive integer $m$, `exists_reciprocal` constructs a unit of the field $K$ of valuation $1/m$. If $m$ is nonzero in $K$, take an $m$-th root of $\pi^{-1}$ and invert it. Otherwise $m\ge 2$, and separable closedness supplies a root of

$$z^m+z=\pi^{-1}.$$

The valuation of $z$ must be negative, so $m\nu(z)<\nu(z)$ and $m\nu(z)=-1$. Inversion again gives the result. Integral powers now give every rational valuation (`exists_value`).

For the torus point, `Chart.exists_valuationShift` realizes the prescribed valuations on a basis of the character lattice and extends them by linearity. The scalar construction above uses just a field frame and supplies the scale of any rational depth in [the reduction](FacetNonTameReduction.md).

The adjoint action of $h$ keeps the toral coordinates and multiplies each root coordinate by the corresponding character. Thus it takes the split bounds at $v$ to the split bounds at zero at the same depth (`Chart.ValuationShift.splitBound_iff`). For any full fixer element $g$, `Chart.ValuationShift.fixer_le_integral` places the conjugate in the integral points of the origin model. `Wild.section_exists` extracts a single integral section whose generic point is that conjugate.
