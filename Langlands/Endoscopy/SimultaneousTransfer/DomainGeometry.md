# Geometric leading terms and cuspidal proper comparison

`Grading.nonarchimedean_iff_of_geometry` specializes the criterion in
`DomainCriterion`. Fix row laws and compatible local data. Assume source
and target geometry, germs for the source graded lifts, elliptic inversion,
local comparison on the cuspidal target, elliptic slice variation, and a
`CuspidalComparison` for each proper representative. Then the exact
nonarchimedean statement for the given rows is equivalent to the
`LocalIndicators` condition for every elliptic coordinate. This condition
tests restrictions of small compact open indicators to the singular
source sets.

For a proper representative, `CuspidalComparison` consists of a local
family on the Levi, a `LeviRows` identification, existence for invariant
cuspidal classes, stability of the cuspidal domain under the given group,
elliptic inversion and local comparison there. The parameter space for
this comparison may depend on the representative. `detect_generic` and
`lift_fixed` give the two proper inputs, restricting full solutions to
generic ones in the lifting argument. Total existence on proper Levis is
unnecessary for these steps.

`sourceSeparation_of_geometry` and `targetLeading_of_geometry` adapt the
arguments of `LocalGrading` and `TargetGrading` to the elliptic domain.
On the source, the conjugation law compares regular evaluations of any
two constant terms whenever their ambient points are conjugate. Hence
higher vanishing and covariance give the required membership on leading
representatives. The geometric cover and separation by evaluations then
detect vanishing at the other Levis in the same degree. On the target,
a further stable restriction is tested at its boundary points. A nonzero
evaluation there would yield a nonzero top evaluation. By the simultaneous
equations this top point avoids the irrelevant and higher restrictions,
contradicting the boundary condition. Target geometry then implies
cuspidality of the leading component.

This is a conditional form of the graded comparison in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.2, p. 76
and I.4.11(i)–I.4.12, pp. 95–97. It does not establish the local germ,
inversion, geometry or singular transfer hypotheses in general.
