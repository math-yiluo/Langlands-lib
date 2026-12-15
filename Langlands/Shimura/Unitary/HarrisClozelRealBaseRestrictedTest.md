# Restricted tests over the totally real subfield

For local Schwartz–Bruhat functions on the CM division group, `divisionRealBaseProduct` evaluates their product over the finite places above a given finite place of the real subfield. It uses `divisionRealBaseFactors` for the coordinates.

Suppose the finite exceptional set upstairs is the full inverse image of the exceptional set downstairs. Suppose also that on each exceptional fibre a Schwartz–Bruhat function downstairs realizes this product. Then `restrictedTest_divisionRealBase` identifies the CM restricted test with the pullback of the restricted test downstairs, using the product levels and the corresponding infinite test.

`RealBaseFactorization.compressionWeight_ne_zero_of_cm` applies when the lower exceptional set contains the bad places of a factorization. It assumes local detection of these products, a nonzero twisted trace at infinity and the indicated integrability and trace class hypotheses. The original closed CM summand then has nonzero compression weight for the CM restricted test.

## Origin and proof

The identity follows from the definition of `L2Factorization.restrictedTest`. Use `atPlace_mem_divisionRealBaseLevel` on the complement of the exceptional set and `infinite_divisionRealBaseAdelicEquiv` at infinity. Group the exceptional product by the underlying place with `Finset.prod_fiberwise_of_maps_to`. Forgetting the proof of lying above a place gives a bijection from `FinitePlacesAbove` to the corresponding filtered set, and `divisionRealBaseFactors_atPlace` identifies the values. For nonvanishing, choose witnesses to `RealBaseFactor.DetectsProduct` on the exceptional fibres, extend the family to all places and apply `RealBaseFactorization.compressionWeight_ne_zero` using this identity.
