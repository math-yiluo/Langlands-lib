# Comparison over an open of the ambient affine space

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6 and 8.8.3–8.8.7, one applies global comparison to parameters with prescribed local behaviour. `openFiberThreshold` specializes the reduction in `TransverseFiber` to a comparison open of the common affine parameter space. A parameter can be given over a field isomorphic over the ground field to the trace field.

## Geometry of the open

`geometricallyIntegral_open` proves that a nonempty open immersion into a geometrically integral scheme over a field has geometrically integral source over that field. In a pullback to a field, the projection back to the source is surjective. The pullback is therefore nonempty. It maps by an open immersion to the base change of the ambient scheme, by cancellation of pullback squares. This gives integrality.

`parameterOpen.locus` regards an open of the spectrum of a polynomial ring as a scheme over the coefficient field. The isomorphism with affine space gives geometric integrality when the open is nonempty. With finitely many variables the open is separated and of finite type, using noetherianity for quasi-compactness.

## The specialization

`parameterOpen.lift` factors a field-valued point through the open using membership of its unique underlying point. `parameterOpen.relabel` precomposes this lift with the spectrum map of a field isomorphism over the ground field. `relabel_val` computes the composite with the open immersion.

For the two charts on the curve, take isomorphisms from a common affine space representing their section functors. The open need only contain the given parameter. This proves nonemptiness, and the inclusion is flat. For sufficiently positive twists, `TracePair.parameterFiberThreshold` applied to the relabelled point gives `IsParameterFiber` together with the required projection formula. This uses `TracePair.HasFiberModels` on the open. In particular, neither membership of the prescribed parameter nor its stable stalk models are consequences of geometric integrality.
