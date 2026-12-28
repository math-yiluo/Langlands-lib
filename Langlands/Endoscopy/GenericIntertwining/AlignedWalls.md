# Matching the intermediate tests along a minimal gallery

This is a reduction on a nonarchimedean line for AGIKMS v3, Theorem
1.8.1, §§2.1–2.3. It records the effect of using different analytic
families of Whittaker functionals in successive rank-one calculations.

`AlignedWalls` chooses a reference test at each chamber with prescribed
endpoints. It takes the two `GammaTests` comparisons on each edge
oriented away from the source. Along a shortest path to the target, the
scale must equal `wallScale`, the inverse product of the lambda factors
of the reduced roots crossed on that edge. The two tests of that edge
must match the corresponding reference tests in the sense of
`TestAlignment`. In the multiplicity-one case this takes a common
nonzero value on a single vector at zero, with analyticity and common
equivariance as specified there. Edges outside the interval have no
alignment or scale requirement.

`GammaTests.forwardRelation` extracts the forward identity in the
original pinning. In a calculation using `DualWord.testsOfRays`, the
change from (S1′) of revised §2.6 has already been made by the
representative correction. At the Shahidi lift the inverse lambda
constant and the gamma factors both use the opposite character.
Keeping the original character on the inverse lambda constant at that
lift would instead be (S2′).

`AlignedWalls.toChamber` inducts on distance from the source. The
triangle inequality puts the predecessor in the same interval.
Meromorphic uniqueness extends the diagonal and composition identities
from their separate accumulating sets to punctured neighborhoods of
zero. Regular flat pictures and `CoefficientRelation.align` give the
new edge identity there for every section. The proof multiplies its
analytic correction by the previous correction. Both have value one at
zero. The field lists concatenate up to permutation by `fields_step`.
The separating weights partition by the signed chamber product, which
accounts also for the higher grades of multipliable roots.

At the target, standardness of the Levi identifies the fields with the
full list of inversion fields. `AlignedWalls.coefficient` uses the full
weight calculation to obtain the ordered product of the table
coefficients, up to the analytic correction. Over the base field,
`coefficientWalls` also supplies the inputs for the two-direction
composition argument from the same edge data, given the stated
nonzero slopes, dualities and centered decompositions. The chamber
realizations, meromorphic family and local comparisons are hypotheses.
