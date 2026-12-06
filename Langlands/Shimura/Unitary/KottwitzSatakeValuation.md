# The unnormalized Iwasawa valuation of a unitary chart

`IwasawaExponents.exponentTranslations` consists of points whose left action on
the quotient by the level translates every exponent by the exponent of the
point's coset. Composition adds these translations, and the inverse point
translates by the negative exponent. These identities give the subgroup laws.

`IwasawaExponents.iwasawaValuation` uses the exponent of a point's coset as its
value. The quotient makes the value right invariant under the level and the
translation property makes it additive along left multiplication by the
subgroup. For the factorization axiom, a representative consisting of a
cocharacter point times an upper unipotent point lies in the translation
subgroup by `IwasawaExponents.exponent_smul`. The original point and this
representative differ by right multiplication by a level element.

`IwasawaExponents.iwasawaValuation_satake_coeff` identifies the coefficients of
the generic unnormalized transform with the sums of rational Hecke values in
each exponent fibre. This follows by evaluating both finite sums term by term.
It relates the chart's normalized formula to the unnormalized Iwasawa formula
underlying Cartier's Satake transform in *Representations of \(p\)-adic groups:
a survey*, Corvallis Part I (1979), §4.2.
