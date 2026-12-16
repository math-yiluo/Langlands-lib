# An invariant measure on the adelic null-vector stabilizer

For an invertible symmetric coefficient $a$, the real and finite stabilizers of the middle vector form `adelicFrameNullGroup`. The measurable equivalence `adelicFrameNullChart` groups their line factors into `adelicFrameLineGroup`, their translation coordinates into the additive adelic algebra, and their skew coordinates into `adelicFrameSkew`. Both skew coordinates use the rational scalar $1/2$.

`frameNullChart` uses the homeomorphism of `HermitianNullTopology`. To check `IsTriangularGroupChart`, `frameNullSkew_mul` shows that the difference between the skew coordinate of a product and the sum of the skew inputs depends only on the line and translation inputs. Evaluate at zero skew inputs to obtain the correction as an element of the skew submodule. The adelic assertion follows by pairing the two charts.

For a finite dimensional simple rational algebra, `measurePreserving_adelicFrameLineAction` shows that the line action preserves every additive Haar measure on the adelic algebra. Extend the two line isometries to triples. Their action preserves frame Haar by `measurePreserving_splitFrameAction` and fixes the two hyperbolic coordinates. Regroup the two line entries and use `measurePreserving_first_of_split` to remove the fixed factor.

`adelicFrameNullMeasure` transports the product of the three coordinate measures. For s-finite input measures, assume a bi-invariant line measure, an additive Haar measure on the algebra and a translation-invariant skew measure. Then `adelicFrameNullMeasure_invariant` proves s-finiteness and both translation invariances using `TriangularGroupMeasure`.
