# Recovering sums of rational fibers from an adelic density

`HasRowTestDensity` specifies that a weighted image under a level map to adelic rows over the rationals has a compactly supported continuous density. The density at rational rows agrees with the given fiber integrals, indexed by a bijection with rational rows.

The rational values are summable by domination for compactly supported continuous functions. In `HasRowTestDensity.tendsto`, unfolding the product of two periodizations in both orders exchanges the role of the density and the approximating kernel. The approximate identity now acts on the continuous periodization of the density. Its value at zero is the sum of the rational fiber integrals.

`HasRowTestDensity.tendsto_sum` assumes integrability on each fiber and the density property also for the norm of the test. Summability for the norm gives integrability for the sum of the fiber measures, with a common nonnegative real weight. Integration against this measure gives the scaled limit.
