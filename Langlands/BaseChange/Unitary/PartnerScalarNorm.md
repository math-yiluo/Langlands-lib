# Scalar norms of partner coefficients

`PartnerProjection.ScalarNorm` says that the product of a coefficient tuple with its conjugate is the image of a single base scalar. It follows when the scalar image is the fixed ring, since the conjugation is involutive.

`ScalarNorm.baseChange` derives the scalar norm property over any test algebra from the original scalar norm and scalar trace identities. On pure tensors the norm scales by the square of the tensor coefficient. In a sum the mixed term is the trace of one summand times the conjugate of the other. Tensor induction therefore gives the result without dividing by two.

For an injective scalar map, `ScalarNorm.units` applies the property to a unit and to its inverse, obtaining mutually inverse scalars. `scalar_injective` supplies the injectivity after base change as soon as one coefficient ring is a nontrivial free module, by faithful flatness.
