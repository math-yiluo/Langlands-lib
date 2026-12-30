# Co-tempered characters and scalar relations over a p-adic field

This is an internal simultaneous application of the component row calculations
to Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Hypothesis 1.10.4 and Theorem 1.10.5 (pp. 32–33), Hypothesis 5.1.1
(p. 97) and Theorem 5.4.1 (pp. 102–103). The matching convention comes
from §1.6 (pp. 21–22). All assertions concern one fixed system of packets.

## Degree ranges

Hypothesis 1.10.4 gives the relations for the tempered parameters of the
specified group and for every parameter of every strictly smaller standard
degree. `component_supplement` proves that under this hypothesis the
component version of Hypothesis 5.1.1 is equivalent to `ComponentSupplement`.
The latter asks for the component tempered subset condition throughout the
weak degree range and both character relations with the pairing for the
other indices of equal degree. In one direction, split the degree inequality
into strict inequality and equality. At equality use the given group's
tempered relations or the equal-degree supplement according to the index.
In the other direction restrict the tempered input to the indicated ranges.

`component_orbital1104` uses this equivalence and the fixed-table character
construction with principal reduction, geometry, assignment outside the
overlap, reference tests and twist data. `ComponentOrbital.split` takes
the positive and negative twisted keys with the required groups and block
multisets and an embedding induced by the two characters. It selects this
choice to apply `localFactors` and then reads off the normalized chart and
both ordered packets. The degrees add to the original degree. Both are
strictly smaller when the representative has nonzero central quotient class.

## Simultaneous application

`PadicOrbitalRows` exposes the place and Aubert family in `PadicCoRows`
and adds `ComponentTwists` for that same family. `coRows` forgets the
additional data. In particular the geometric witnesses, towers for the
scalar calculation and compatible ordered systems have one assignment.

`PadicCoPrinciples.orbital` assumes the row principles, the p-adic rows
through the target degree, the induction conclusions strictly below that
degree and `PadicOrbitalRows`. It derives the early steps and tempered
generator tests, then the two hypotheses and the supplement by the component
boundary. Generator tests and overlap spans supply the reference tests.
The scalar argument uses the assignment in `ComponentOrbital`. Together
with the character relations and multiplicity freedom of those packets this
gives the co-tempered stage. `componentBridge` supplies its distributional
relations, and the endpoint comparison yields the point version of the
stage. The argument uses no late comparison at the target. The p-adic
rows and the geometric, matching and scalar inputs remain hypotheses.
