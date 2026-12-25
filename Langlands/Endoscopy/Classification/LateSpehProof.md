# Unitarity of the assigned general linear blocks

`Langlands.Endoscopy.Classification.lateSpeh` proves `LateSpehStatement`.

Given a quotient presentation, apply `NormalizedIntertwining.isUnitarizable_of_isSquareIntegrable_of_isIrreducible` to the square-integrable inducing representation. Together with the two original hypotheses this gives `SpehDatum.IsDiscreteSeries`. Obtain a Speh representation from `spehExistenceUniqueness`. The uniqueness clause of `IsSpeh` identifies the specified irreducible quotient with this Speh representation. Transfer the positive form supplied by `spehUnitarizability` along the resulting isomorphism of smooth representations. Restrict the action along the specified group isomorphism and transport along the equivalence with the assigned model. This use of uniqueness is essential because the induction of the centred string need not itself carry a positive invariant form.

For a proper presentation apply `ProperInduction.gl_smaller` to each chosen block. This allows the corresponding quotient identification in `ProperSpeh` to supply the positive form just constructed. Retain the same normalized model and assigned decomposition.
