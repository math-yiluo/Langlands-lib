# Integral block orbits from local fields

`UnramifiedFieldOrbit` consists of a multiplier field, one orbit of coefficient fields with conjugation, and maps preserving normalized valuations. Its fixed tuples come from the multiplier field. A distinguished coefficient detects nontriviality of conjugation.

`integerConj` restricts conjugation to the coefficient orders. For an invariant integral tuple, its multiplier lies in the multiplier order because the continuous field embedding at the distinguished coefficient reflects integrality. Conversely scalars commute with conjugation by the defining compatibility. At an exchanged pair, a single coordinate idempotent witnesses nontriviality on integers. At a fixed index, either the moved field element or its inverse is integral, and inversion preserves the inequality. The other entries can be replaced by zero when necessary.

`integral` thus constructs an `IntegralBlockOrbit` for any compatible family of block shapes. The scalar towers follow from the composite field maps, and the finite free étale properties come from `UnramifiedMap.integer_properties`. The shapes have equal length because the orbit consists of the distinguished index and its conjugate, and reversal preserves length.
