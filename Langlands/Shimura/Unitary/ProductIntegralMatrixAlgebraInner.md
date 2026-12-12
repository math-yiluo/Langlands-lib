# Integral conjugators over products of valuation rings

The map `productValuationInclusion` includes a product of valuation subrings
in the product of the corresponding fields.

The theorem `exists_integral_unit_conj_of_algEquiv_pi` applies to an
automorphism of a full matrix algebra that fixes the coefficient product
and preserves the product of integral matrix rings. The product
Skolem–Noether theorem supplies a conjugator over the fields. Applying
`UnitaryMatrixOrder.exists_integral_rescaling` to each factor makes both
the conjugator and its inverse integral. The factorwise scalars cancel
from conjugation, so the resulting integral matrix unit implements the
original automorphism.
