# Pasting coefficient squares for a Frobenius correspondence

The comparison `correspondenceBaseChangeIso` identifies two successive inverse images of a coefficient diagram with the inverse image along the composite scheme morphism. For a correspondence with two legs, `correspondenceCoefficient_paste` uses this comparison on both legs to identify the coefficient map for two successive base changes with the coefficient map for the pasted square. The proof applies the composition law for inverse-image squares on each leg and naturality of the composition isomorphism to the coefficient map.

When the coefficient map factors through another diagram on the correspondence scheme, `globalOperator_factor_app` identifies the stage operator with Frobenius pullback followed by pullback with the forward coefficient map and the torsor trace with the reverse coefficient map. The equality follows by functoriality of cohomology and the definition of the torsor trace.
