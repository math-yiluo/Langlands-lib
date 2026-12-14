# Continuity of restricted matrix coordinates

`AdjointPattern.tensorEntry` is the linear map taking one matrix entry after extending the support algebra from $R$ to $S$. With the module topologies over the topological ring $S$, the map is continuous. Composing with the homeomorphism of `SimilitudePointTopology` and the continuous projection from the unit group gives `continuous_affine_entry`. The projection to the multiplier gives `continuous_affine_multiplier` in the topology on units.

For an integral block orbit over $A$ the test ring is $S=R\otimes_A k$. Assume it is a topological ring with continuous maps $t\mapsto r\otimes t$ for every $r$. Then `AffineWeil.continuous_tensorPointsEquiv` gives continuity of passage to this test ring. Composition gives `IntegralBlockOrbit.continuous_entry` and `IntegralBlockOrbit.continuous_multiplier` for the evaluation topology on the restricted points.
