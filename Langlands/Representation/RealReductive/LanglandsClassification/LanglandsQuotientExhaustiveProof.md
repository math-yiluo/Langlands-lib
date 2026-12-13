# Exhaustion by Langlands quotients

`Langlands.RealReductive.langlandsQuotientExhaustive` proves that every
irreducible admissible Harish-Chandra module for a group of inner type
is a Langlands quotient. The algebraic module has carrier universe
`max v w` and the inducing Hilbert space has carrier universe `w`.

The proof first applies `temperedRealizationFromDiscreteSeriesInputs`
on each zero Levi. The Casselman quotient theorem makes the minimal
exponents available. A face on which the split parameter is imaginary
leaves strict inequalities on its zero Levi, where the discrete-series
realization criterion applies. Temperedness of unitary induction and
realization of the embedded Harish-Chandra module give the required
tempered representation.

Next `extremalParabolicCoinvariantFromExponents` uses this criterion,
Langlands decomposition, the Casselman quotient theorem and
central-character admissibility. It produces a nonzero covariant map
from ordinary coinvariants. Passing to the opposite of the selected
face pair puts the real part of the inducing parameter in the open
positive chamber.

Finally `langlandsExhaustionFromCoinvariants` uses `inductionBasicStatement`,
`temperedOppositeIntertwining` and `temperedOppositeCoefficientLimit`.
Frobenius reciprocity turns the map on coinvariants into a nonzero
intertwiner to the opposite induction. Irreducibility makes this an
embedding, so the opposite-induction submodule theorem identifies the
original module as a quotient for the inducing pair.

The argument follows Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition
(2000), IV.3.4–3.5 and IV.3.7, printed pp. 82–84, followed by IV.4.7
and IV.4.11, printed pp. 85 and 87.
