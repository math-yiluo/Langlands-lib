# Induction of an equisingular point in an orbital quotient

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.7, pp. 199–203, use the orbital integral of the same
element in the larger Levi when the element is equisingular. Induction
is the transpose of the constant term as in I.5.1, pp. 119–120. This
module derives that identification in the test quotients used by
`InductionRows`, under explicit integral hypotheses.

## One point

`ConstantTermRows.EquisingularPoint` gives a parabolic chart $P$, a
source point $x$, and two quotient measures on the source and target
orbits. The ambient and Levi Haar measures satisfy the chart Iwasawa
identity. The inclusion identifies the two chosen subgroups of the
centralizers by a topological isomorphism preserving their Haar
measures. The character is continuous in complex coordinates and
trivial on the radical. The test quotient map agrees with the
normalized parabolic integral.

Suppose the source value is $d$ times the given orbital integral. The
commutator at $x$ sends radical Haar to $a^{-1}$ times itself, with
$a>0$. The target orbit integral is assumed absolutely convergent on
every test. `Represents` asks for this point integral at $j(x)$ with
the scale
$$
  d\,r(x)\,a,
$$
where $r$ is the chart square root of the modulus. These conditions
express the measure comparison used at an equisingular point. The
module does not infer them from an abstract centralizer condition.

`represents_induce` applies `ParabolicChart.jacobian_of_map` to extend
the single commutator calculation along the source orbit. Applying
`parabolicOrbit` to the quotient test identity then proves the target
formula for the induced distribution. Surjectivity of the target test
map proves `induce_eq` for any value with that formula.

## General-position pairs

`InductionRows.PointRows` asks for a family of point values in the
Levis up to $H$. For each Levi the values on a moving fiber must
eventually have the target formula above, starting from the chosen
source point measures. For each nested pair $B'\leq R\leq H$ the
same values must eventually satisfy the weighted face formulas
`orbitRows` of `ParabolicFaces`. The weighted formulas are a distinct
input. Neither condition refers to the induced values in its conclusion.

`PointRows.pairs` intersects the neighborhoods for the two point
formulas and the face formulas, then uses finiteness of the index
set. A distribution represented by a given source point integral is
unique. Applying `induce_eq` twice identifies both induced entries
with the ones in the face formulas. `PointRows.interval` restricts to
the pairs needed by `Stages.IntervalTests`, since a nonzero splitting
determinant implies $B'\leq R$.
