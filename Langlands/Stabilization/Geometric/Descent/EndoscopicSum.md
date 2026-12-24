# The endoscopic rational sum

In Arthur, *A stable trace formula II. Global descent formulas*, §2,
Corollary 2.2(a), pp. 25–26, formula (2.8) has the same indices and
weights as (1.4). `InvariantTerm.endoscopicValue` uses the elliptic
endoscopic coefficient of *A stable trace formula I. General expansions*,
§7, (7.1)–(7.4). It sums once over each unipotent label in the local
component orbit and divides by the order of the full rational centralizer
modulo the rational points of the neutral centralizer in the quotient.
`InvariantSum.endoscopicInner` uses zero when the outer indicator vanishes.
`InvariantSum.endoscopicValue` sums with that indicator over the rational
semisimple fibre.

The ordinary Jordan correspondence identifies the orbit of every coordinate
whose transported form is the given basis element. Hence `endoscopicValue_eq`
permits any such coordinate. For a connected full centralizer in the
quotient, `endoscopicValue_of_connected` uses the connected specialization
of the normalized orbit to give a single coefficient, as in (1.8).

`CoefficientFamilies.eqOn_unipotent` assumes the geometric recursion
statement, its elliptic support inputs and the coefficient comparison on
admissible unipotent indices in the extended elliptic set. Unipotent labels
are admissible by the identity class criterion, including nonorbital labels.
Outside the extended elliptic set, the recursion gives vanishing of the
endoscopic coefficient. Inclusion of the ordinary elliptic set in the
extended one and ordinary support give vanishing of the invariant coefficient.
Thus comparison holds on the entire unipotent basis. With this pointwise
input on the descendants, `endoscopicValue_eq_value` compares each orbit
sum and `endoscopicInner_eq_inner` identifies the two functions of rational
classes. These results compare the right sides of (2.8) and (1.4) under
the stated hypotheses. They do not assert the ambient descent formula.
