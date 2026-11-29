# Laws for rational group translation

`action_unit` proves the identity law on any test where the identity
translation is defined. The open on which it is defined contains the
group chart, where the action is the original multiplication by the unit.

`action_mul_of_defined` proves the composition law whenever all three
translations are defined. The translations may use different charts in
three integral models of the same smooth connected group. The open of
composable inputs is an open in the triple product. At its generic point
the inputs and both products lift into their charts, so the two maps
agree by associativity of the original group. Reducedness and
separatedness extend the equality throughout the open, and every test
with three defined translations factors through it.

This gives the comparison of defined compositions used in
[Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic Groups*,
§4, Lemma 4.3](https://arxiv.org/abs/1311.6060v2).

`ProperSchemeCover.openOver` and `ProperSchemeCover.openOverι` give the open object over the base and its inclusion.
