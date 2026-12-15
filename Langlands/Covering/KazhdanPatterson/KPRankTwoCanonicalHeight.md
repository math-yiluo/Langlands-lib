# Height cutoffs on the canonical quotient

`canonicalHeightCutoff` takes the image of `quotientCutoff` under `canonicalNormOneQuotientHomeomorph`, the homeomorphism induced by inclusion of norm-one representatives into the quotient by rational points and the positive split centre. The image is measurable by the Borel isomorphism and compact in relative rank one for a positive direction.

`tendsto_canonicalHeightCutoff_compl` proves that its complement has canonical measure tending to zero. The common cusp height bound gives eventual membership for every norm-one class. Surjectivity gives an empty intersection of complements on the canonical quotient. The height inequalities make these complements decreasing, so continuity of the finite quotient measure proves the limit.

`SeriesIntegrable.comp` pulls back an absolutely integrable family along a measure-preserving map by change of variables in each norm integral. `cutoffSeries_image` restricts a measure-preserving embedding to the preimage of an image set, takes its product with the identity in the parameter and changes variables in each inner integral. `canonicalHeightCutoff_series` applies this to the canonical quotient, using `measurePreserving_canonicalNormOneQuotientHomeomorph` with the specified norm-one quotient Haar measure.
