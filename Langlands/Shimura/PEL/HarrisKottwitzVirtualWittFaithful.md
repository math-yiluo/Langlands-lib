# Faithfulness over the rational Witt vectors

`VirtualWitt.pullLinear` is contravariant pullback on rational endomorphisms of an abelian scheme over the given perfect field. `pullLinear_injective` proves that its extension to the fraction field of Witt vectors is injective.

The proof uses a basis of rational endomorphisms. A linear relation between its images remains a relation after applying Witt Frobenius to all coefficients. Indeed, the endomorphisms commute with Frobenius on the rational module and this Frobenius is onto.

Induct on the finite set of indices supporting a relation. Normalize a nonzero coefficient to one. Subtract the normalized relation from its Frobenius transform to remove that index. The induction hypothesis forces every remaining coefficient of the difference to vanish. Thus the normalized coefficients are fixed and come from the p-adic field by `VirtualWitt.fixed`.

Over that field the images are independent by `rationalHomTowerMap_injective` and `DieudonneRealization.rationalMap_injective`, using the scalar and pure tensor formulas for the two maps. This contradicts the coefficient one and completes the induction.
