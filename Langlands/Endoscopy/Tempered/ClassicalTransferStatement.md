# The action on generic constituents from a Levi transfer identity

`ClassicalTransferStatement` is a conditional form of the calculation in
AGIKMS, Lemma 6.3.1, pp. 106–107, applied to the tempered setting of
Appendix D.2, pp. 181–182. It combines the defining transfer relation on
the inducing group with the Whittaker equation of Theorem 1.8.1(1).
The residual group has positive standard degree. The split binary plane
when treated as a moving linear block requires a separate calculation.

## The given data

The inducing family consists of pairwise inequivalent irreducible
admissible representations of the Levi. Its fixed subtype is taken for
the actual lift. In a measure-preserving product chart the lift acts on
each cycle factor and on one residual factor, and has finite order as an
automorphism. A bijection with the positions in the proper Levi list
records all the block sizes. The given equivalences realize the fixed
representations as external tensor products. The subgroups and characters
are compatible on the axes and the whole unipotent subgroup.

`HasCycleBlock` describes one of the linear factors. In the cycle chart
it is a tensor power, the last transition uses the prescribed twist, and
the character, test relation, measures and orbital sums have the indicated
single-block descriptions. `IsBlockCharacterSource` supplies the single
spectral input with its Whittaker datum. The statement assumes ECR1 on
tempered parameters of smaller standard degree.

On the residual factor the input is a paired, multiplicity-free tempered
packet with injective pairing and vanishing Arthur element. The statement
uses lower-degree ECR2, the specified relations for sums of matches,
existence of such matches, and the residual comparison of orbital and
spectral distributions after extension to the coset and extension by zero
from the connected pair. In the outer case the detection input is explicit.
The connected Haar measure is the restriction of the full measure. The
component representative acts by conjugation in the residual chart.

For each full packet occurrence the restricted representation is split
into irreducible summands. The tags onto the fixed subtype identify these
summands with residual factors, and their connected labels are the full
signs on connected elements. Each coset admits a representative carrying
the Whittaker datum into itself. The selected indices meet every
restriction. Strong genericity is required on this selection and the
one-dimensionality of nonzero Whittaker spaces on the full residual list.

`Defines` is the transfer hypothesis on the actual paired operators. For
all tests with equal product orbital sums, the source is the sum of twisted
traces over **all** restricted occurrences divided by the component index.
The target is the weighted sum of characters of external tensor products.
The analytic hypotheses include the open-cell geometry, smoothness,
heredity geometry, Jacquet values and the Whittaker equation. They refer
to the same inducing models used in `Defines`.

## Conclusions

Standard degree decreases at the residual group and at each linear block.
In the given chart every paired operator is a scalar times a tensor of
factor extensions. Assigning the scalar to the residual factor makes each
factor preserve all its Whittaker functionals. For a lift differing by a
central Levi element, operators satisfying the same transfer hypothesis
have identical linear maps. The inducing Whittaker functionals are
preserved on the entire fixed family. The induced self-maps fix every
generic summand there pointwise.

On the selected family the strong generic member property holds on the
Levi. In the indicated admissible inductions with the specified splittings,
their self-maps have diagonal blocks given by scalars. Exactly one
occurrence is generic, its scalar is one and its inducing label is trivial.
There is a nonzero test with operator sum one on this selection. This
distinction permits two generic conjugate summands in the unselected
list. The assertion presupposes the charts, transfer and parameter data
above and makes no existence assertion for them.
