# Fiber densities in product coordinates

Suppose a level map on $E$ has continuous coordinates $j(v,p)$ in which the level is $v$ and the measure is the image of $dv\,dp$. Suppose a second level map on $X$ has continuous fiber densities with measures $\nu_y$. For a compactly supported continuous test $f$ on $E\times X$, `chartFiberDensity` integrates $f$ against the product of the image of $dp$ at fixed $v$ and $\nu_y$.

`HasContinuousFiberDensity.chart` assumes that the inverse image under $j$ of the first projection of the closed support of $f$ is compact. This allows charts that degenerate outside the region of interest. Under this hypothesis the density is continuous and compactly supported. Integrating it against a continuous level function gives the integral of $f$ weighted by the pullback of that function.

The proof bounds the support in the new coordinates by the product of the compact inverse image and the second projection. Integration in $p$ gives a continuous compactly supported test on $V\times X$ by the constant-family case of `continuous_fiber_integral`. The product integration formula in `ContinuousFiberDensity` then applies. Changing variables and using Fubini identifies the two fiber integrals with the stated product measure.
