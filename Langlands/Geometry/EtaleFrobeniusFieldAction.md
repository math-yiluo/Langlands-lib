# The field automorphism acting at a Frobenius-fixed point

For a map `x` and an endomorphism `g` of its source with `g ≫ x = x`, `pointSectionsPullback` takes sections along `g` and applies the canonical comparison of pulled back coefficients. This gives an endomorphism of the diagram of sections at `x`.

The theorem `pointFrobeniusOperator_eq_inverseFrobenius` applies to a field-valued point fixed by absolute Frobenius. It compares the canonical Frobenius structure at the point with section pullback along an inverse of absolute Frobenius on the point source. The proof uses naturality to compose the point coefficient map with the triangle comparison for absolute Frobenius on the source. The composite induces the identity on sections. Compatibility of sections and the triangle comparisons with composition then identifies the original map with pullback along the inverse.
