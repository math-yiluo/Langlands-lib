# Presentations of multiplier algebras

`MultiplierPresentation F S` identifies the topological multiplier ring $S$ with a product of unramified extensions of $F$. The ground case uses a singleton product and the upper case uses the given product. `model` changes the scalar map of a similitude model along this identification and leaves its unitary matrices unchanged.

The `Fibre` over a scalar factor consists of the coefficient indices at which its coordinate idempotent acts as one. `Fibre.scalar` computes the scalar action there by evaluation at that factor. Its `embedding` preserves normalized valuations by `UnramifiedMap.ofTriangle`. The lower map is unramified by the product presentation. For the composite, `SimilitudeScalarValuation` supplies the valuation formula at fixed indices and `SimilitudeLeviProductCoefficientValuation` supplies it at exchanged indices. Continuity of the remaining map follows by inserting a single coordinate and evaluating the continuous scalar map.
