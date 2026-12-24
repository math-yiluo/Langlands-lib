# Fibres of the matching map on surviving twists and ordinary Lie classes

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–154, counts the pairs in the surviving part of the matching
family just before (2). The common Lie representatives in (3)–(4)
allow this count to be written on a product.

For `D₀ : CommonTwists B₀`, `D₀.Pairs` is the product of the surviving
twist indices with the smaller ordinary quotient in (4). Given a
refinement `J`, `J.pairEquiv` identifies the numbered family with this
product via `D₀.z` and `J.ordinaryEquiv`. The product is finite.
`J.phi` takes the shifted Lie representative of the ordinary class,
transports it by the integral correction of the given twist, and uses
the exponential and twisted torsion part in `descentPoint`. The result
is read in the original rational space by `B₀.levi.point`.

`phi_pairEquiv` identifies this point with the point of the numbered
family. It belongs to the matching locus, and two Levi-conjugate such
points have the same twist index. For fixed `D₀`, uniqueness of the
central translation in `diagramLeviShift` implies that two choices of
refinement lift each ordinary representative into the same ordinary
class. Thus `ordinaryEquiv_eq` and `phi_eq` give independence of the
refinement, including its choice of projection.

`J.matchingFibre δ` uses rational Levi conjugacy to the point $\delta$.
For a class representative conjugate to $\delta$, `labelEquiv` identifies
this fibre with the fibre of the numbered labels. The proof uses
`SurvivingClasses.move` in one direction and `label_eq` in the other.
`matching_cases` applies coverage by the original matching representatives.
An empty fibre forces every ambient conjugate of the point to miss the
unit. A nonempty fibre has the count of `DiagramSurvivingFamily.count`,
which therefore applies whenever some conjugate meets the unit.

At $\delta=\phi(y,X)$, `componentIndexAt` takes the full stabilizer in the
Levi and the stabilizer inside the neutral centralizer of the twisted
torsion part. The latter uses the range of the actual neutral embedding
`D₀.neutral`. `neutral_range` and `SurvivingClasses.index_eq` identify the
index with the component index of the original representative.
`multiplicity_at` proves the index is nonzero and gives both
$|\phi^{-1}([\delta])|\,m=h$ and $|\phi^{-1}([\delta])|=h/m$, where
$m$ is this index and $h$ counts the surviving twists.
