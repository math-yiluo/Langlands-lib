# A proper model with a height-one valuation center

`properDivisorialModel` starts with a normal integral proper scheme
over a field and a valuation subring of its function field with
specified center on the scheme. If that center is nongeneric and the
residue transcendence degree loses at most one from the generic
degree, the construction produces a normal integral proper model over
the scheme on which the lifted center has height one. The model
shares a dense open of the original scheme.

Lift enough residue-independent elements to the valuation ring to
define a map to affine space. After compactifying affine space, extend
the associated generic map to a dense open and compactify its graph
over the product. Normalize relatively in the dense open. Properness
lifts the valuation's center to this model. Its image in affine space
is generic by residue independence, which gives the lower bound for
the residue transcendence degree at the lifted center.

This uses the residue-coordinate construction of the birational
modification in [Milne, *A Proof of the Barsotti–Chevalley Theorem on
Algebraic Groups*, §4, Lemma 4.4](https://arxiv.org/abs/1311.6060v2).
