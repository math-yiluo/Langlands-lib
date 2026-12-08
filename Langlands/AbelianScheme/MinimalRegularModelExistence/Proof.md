# Existence of minimal regular models

`minimalRegularModelExistence` proves `MinimalRegularModelExistenceStatement`
for a smooth proper geometrically connected curve over the specified
fraction field of a discrete valuation ring. It starts with the schematically
dense Nagata compactification supplied by `ProperDvrModel.ofProper`. This
model is proper and flat with the given curve as its specified generic fibre.
`curveModelResolution` gives a proper morphism \(r:Y\to X\) to this model
such that the composite \(Y\to\operatorname{Spec}R\) is a regular proper
model with the same generic fibre.

`minimalRegularModelOfRegularModel` chooses, among the regular proper
models receiving a morphism of models from \(Y\), one whose special fibre
has the fewest irreducible components containing two distinct points.
Every morphism of models from the chosen model to a regular proper model
of the same curve is an isomorphism. The proof returns the chosen scheme,
its structure morphism over \(R\), and the generic-fibre inclusion.

The order of these steps follows the Stacks Project, *Semistable Reduction*,
version ed88ff78, `stacks-project-ed88ff78-semistable-reduction` (SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`),
Proposition 8.6 (tag 0C2W, p. 35). The proper-model construction uses
schematic closure as in Lemma 8.1 (tag 0C2S, p. 33). The resolution theorem
is the proper-model case of Lemma 8.3 (tag 0C2U, p. 34). The component
count adapts the termination argument of Lemma 8.5 (tag 0CD9, pp. 34–35).
[Proposition 8.6](https://stacks.math.columbia.edu/tag/0C2W),
[Lemma 8.3](https://stacks.math.columbia.edu/tag/0C2U),
[Lemma 8.5](https://stacks.math.columbia.edu/tag/0CD9).

The resolution uses the sufficient implication of Lipman's criterion
from the Stacks Project, *Resolution of Surfaces*, version ed88ff78,
`stacks-project-ed88ff78-resolution-of-surfaces` (SHA-256
`6c6efffce73e982fa6c090792042a1842e7f53816a18c24ea172749571fa3db7`),
Theorem 14.5 (tag 0BGP, p. 42).
[Theorem 14.5](https://stacks.math.columbia.edu/tag/0BGP).
