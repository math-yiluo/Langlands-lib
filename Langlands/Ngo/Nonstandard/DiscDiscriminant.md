# A reduced equation for contact with the cameral discriminant

The transversality argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1 and 8.6.6 uses reduced equations in a formal disc. For a cameral twist this module computes such an equation for the full root discriminant. The computation takes place on the quotient, where the discriminant is reduced in good characteristic.

## The global section on an extended disc

`CameralChartData.discDiscriminant` evaluates `Hitchin.discriminantSection` on the pullback of a formal disc along a field map. It uses the restriction of the given line frame. The value is a formal power series over the extension field. The definition makes no choice of torsor section.

`discDiscriminant_eq` splits the torsor in any frame on the original disc. Compatibility of the discriminant morphism with the chart identifies the projection to the discriminant line with the split discriminant morphism applied to the framed point. Naturality of global sections on affine spectra then reduces evaluation of the line coordinate to evaluation of the product of roots.

## A single equation for all field extensions

`MovingJet.reindex` relabels a polynomial chart by an equivalence. The formula `localArc_reindex` follows by composing the coordinate homomorphisms. In `discriminantChart` the field of the disc is algebraically closed. Take a torsor section there and choose polynomial generators for the invariant ring. Relabel the chart to use the specified index set of size equal to the rank. Pull back the root discriminant through the resulting polynomial presentation. Its principal ideal is radical and its generator is a nonzero divisor by `Langlands.Ngo.toralDiscriminant`. The generator is therefore squarefree, and the algebra equivalence preserves this property.

For each extension and section, `ToralDisc.arc_compat` gives the invariant arc. The evaluation homomorphism on the polynomial ring agrees with evaluation through this arc on constants by scalar compatibility and on variables by the chart formula. The root discriminant commutes with scalar extension, so the resulting series equals `discDiscriminant`. In particular the equation and trivialization are chosen before the extension and the section.
