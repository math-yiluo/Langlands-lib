# Standard elements of the presented Iwahori–Hecke algebra

The module derives its results from `Transport.HeckeRel` of
`Langlands.Endoscopy.Weighted.FacetIwahoriHecke`. All coefficients lie in
an arbitrary commutative real algebra `A`. In particular the proofs apply
both to complex coefficients and to the real group algebra used for heights.

`heckeBasis_one`, `heckeBasis_mul` and `heckeBasis_quadratic` apply the
quotient map to the three defining relations, writing the scalars in the
quadratic relation as scalar multiples. In the reverse direction,
`existsUnique_heckeHom` extends any family satisfying these relations to a
unique algebra homomorphism. The map on the free algebra respects each
constructor of the relation, so it descends. Uniqueness follows from the
universal properties of the free algebra and the quotient.

Suppose `s` is a length-one reflection with `ℓ(n) = ℓ(ns) + 1`. Then
`T_n = T_{ns} T_s`, so `heckeBasis_mul_descent` computes
`T_n T_s = (q_s − 1) T_n + q_s T_{ns}` by the quadratic relation.

`span_heckeBasis` assumes three length properties. Right multiplication by a
length-zero element preserves length, right multiplication by a length-one
reflection changes length by one in either direction, and every element of
positive length has a right descent by such a reflection. Under these
hypotheses the standard elements span the whole algebra. Indeed, their span
is closed under right multiplication by each `T_s` by the two product
formulas. Induction on length gives stability under right multiplication by
any `T_n`, using `T_n = T_{ns} T_s` in the positive-length case. At length
zero the length-additive relation applies directly, including all elements
of the alcove stabilizer. Induction in the free algebra now gives stability
under arbitrary right multiplication. The span contains the unit, which
proves the assertion. No independence of the standard elements is needed.
