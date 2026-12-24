# Separated comparison at an ordinary elliptic parameter

This is a conditional application of the ordinary count of `EllipticOrbits`
to the Hecke comparison. See Arthur, *The Endoscopic Classification of
Representations*, §4.4, pp. 191–198, (4.4.3)–(4.4.10) and Lemma 4.4.1,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §5.6, pp. 125–129, (5.6.13)–(5.6.32)
and Lemma 5.6.1. The target projection is the character average for the
multiplicity formulas in Arthur §1.5 and Mok §2.5.

`OccurrenceModel.EllipticData` uses a finite set of data containing the
active set at the level $S$. It specifies the orbit count, identifies the
ordinary coefficients with the given `iota`, assumes exponent dividing
two, and gives the endoscopic sign identity with translation by the
distinguished component $s_0$.

At a chosen transfer $y$, `Values.stable` assumes the stable formula at
each datum, including the ambient datum if present. Each lift contributes
its sign times the product of its local stable values divided by its
component order. This specialization has trivial connected centralizer
factor. `Values.transfer` identifies the individual local values at a lift
over $s$ with the occurrence sums at $s_0+s$, up to scalars with product
one over the infinite places and $S$. `Values.product` multiplies the
identities and cancels the scalars. Tests at additional inactive data are
zero, so linearity allows the weighted sum to be taken over the enlarged
set. `Values.weighted_eq` now applies `EllipticOrbits.project`.

`WeightedProducts.of_elliptic` assumes matching tests and these values
on the separated generators, with the prescribed finite trace values and
factorization at infinity. It uses the empty proper spectrum condition in
`HeckeLevi.Comparison` to set the proper remainder to zero on that fibre.
This supplies `WeightedProducts` for the continuation argument in
`JointComparison`. The stable formula, sign and transfer identities, orbit
data and exclusion of proper contributions are separate inputs.
