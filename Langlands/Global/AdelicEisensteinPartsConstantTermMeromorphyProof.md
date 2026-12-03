# Meromorphy of the constant terms of the main part and remainder

`Langlands.Global.eisensteinPartsConstantTermMeromorphy` proves
`EisensteinPartsConstantTermMeromorphyStatement`.
For standard parabolics `R ⊆ Q`, the constant terms along `R` of the main part and the
remainder are meromorphic in linear coordinates on a common holomorphy domain `D'`.
The domain contains every imaginary parameter in the intersection of the holomorphy
domain `DE` of the Eisenstein family and the common holomorphy domain `DM` of the coefficients.

## Proof

The Lean proof applies `eisensteinPartsConstantTermMeromorphyReduction` to
`relativeEisensteinConstantTermMeromorphy`. The latter supplies continuity, invariance, and
constant-term meromorphy for each continued relative series on its given holomorphy domain.
The reduction uses meromorphy of the ordinary-family constant terms on `DE`. For each indexed
relative series with inducing parabolic contained in `Q`, it pulls back its holomorphy domain
along the surjective Weyl parameter map and intersects the result with `DM`. These sets and
`DE` have an open dense intersection `D'`. The Weyl maps preserve imaginary parameters, and
each of the relative domains contains the imaginary axis.

Continuity and invariance give integrability of the relative constant-term integrands on `D'`.
Linearity expresses the constant term of the main part as a finite sum of products of
meromorphic coefficients and relative constant terms. Transitivity identifies the ordinary
family's constant term along `Q` and then `R` with its constant term along `R`. The remainder's
constant term is the difference of this function and the main-part constant term, and is
meromorphic on the same domain.
