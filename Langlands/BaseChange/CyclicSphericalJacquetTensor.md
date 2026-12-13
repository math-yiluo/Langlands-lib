# Spherical tensor traces of normalized Jacquet modules

`CyclicSpherical.jacquetTensor` evaluates the obtuse Jacquet term on a product of spherical tests with prescribed determinant orders. The cutoff is constant on the tensor's support. If one of the block ranks is indivisible by the cycle length $r$, `cyclicJacquetTraceReduction` gives zero. Otherwise it reduces the trace to the restriction of the descended operator to the balanced summand.

The Levi intersection of the column parahoric preserves the product test on both sides. Indeed each projection is in the corresponding block column parahoric and hence in its maximal compact subgroup. The descended operator fixes the invariant vectors by `cyclicJacquetColumnFixed`. On the restricted representation the integrated test therefore has image fixed by that operator. Cyclicity of the finite rank trace allows us to take the ordinary trace.

Transport to the external tensor product describing the balanced summand, with product Haar measure normalized on the integral points. The factors are the shifted cyclic products evaluated by `shiftedRow`. Their product vanishes unless every block has rank $r$. In that case the result inside the obtuse chamber is the product of the shifted Satake values, with the exponent of each shift determined by its position in a source row.

This argument is an internal step in the spherical trace computation of J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), VIII.2–3, printed pp. 892–894. The comparison is used in `CyclicInductionSphericalSlopeTrace`.
