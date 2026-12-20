# Fibres and adjoint cancellation in Lie descent

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, first averages over the surviving classes of the
prime-to-\(p\) part in (2). Equations (5) and (6) then refine the
Lie classes and change transfer factors. `LieDescentRow` describes
one of the resulting sums
\[
  b\sum_{c\in C}\Delta(c)J(c).
\]
The scalar \(b\) can include a Levi determinant and the multiplier
from changing transfer factors. The weighted integral \(J(c)\) uses
the point, lattice, measures and heights of the same
[LieSumData](StableMeasure.md) at which the factor is evaluated.
`sum_term` distributes \(b\) over that finite sum.

`Groups W J` records an assignment from each Lie class in each row
and each of \(n>0\) copies to a group index. For each group index
the input term must equal \(1/n\) times the sum in its fibre.
This is a sufficient condition derived from the averaging in (2).
The map can depend on the copy, as the group element in (2)
depends on the choice of the prime-to-\(p\) part. If that choice
also changes the row itself, one may incorporate it into the row
index with its coefficient and use a single copy.
`sum_eq` interchanges the finite sums. Each summand occurs at exactly
one group index in each copy, so the number of copies cancels.
There is no assertion here that a particular descent gives these
fibres.

For §5.4(i), `Cancels` supplies a stable orbit with rational
representatives, the [Lie transfer factor](LieOrbitFactor.md) on it
and an adjoint lift with nontrivial character. Its action on classes
must admit [term transport](LieTermTransport.md), including preservation
of the quotient measure and translation of the vertices.
`value_zero` obtains equality of the individual integrals by
`TermTransport.term_eq`, applies
[LieSumData.value_zero](LieClassConjugation.md) to the inner sum
and multiplies by the scalar. The existence of a suitable lift
from ramification is a separate geometric input.
