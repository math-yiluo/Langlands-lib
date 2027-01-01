# The genuine lift for a signed reduction

`ReductionLiftStatement` concerns Construction 5.4.3, Lemma 5.4.4,
Proposition 5.4.6(1) and Corollary 5.4.7 in the forward setting (5.5.1)
of Proposition 5.5.1. See T. Kaletha, *On L-embeddings and double covers
of tori over local fields*, Amer. J. Math. **148** (2026), pp. 1266–1268
and 1274 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Let $f:S\to T$ and $π:R\to A$ satisfy `D.IsReduction E f π`. For each
choice of compatible representatives the map $U$ of
`ReductionCoordinates` sends a lift over $x$ to one over $f(x)$ by the
prescribed norm products. `CoverDatum.IsReductionLift` requires a continuous
homomorphism $g$ of the **quotient** groups with

$$g([ε,u])=[ε,U(u)]$$

for every such choice and every presentation. The definition also requires
the identity on $μ_2$ and the commutative projection square. The statement
asserts existence and uniqueness with this formula. In particular the output
class is independent both of the presentation and of the choices for $U$.
The two squares alone need not characterize the homomorphism.

The local inputs used here are `IsDoubleCover` on each side, existence of
algebraic χ-data on the target, and `IsQuadraticReduction`. The last is
the quadratic restriction calculation isolated in `ReductionInflation`.
The source is a torus. There is no characteristic assumption and no Weil
group in the lift statement. Indeed the product identity in
`ReductionCoordinates` for a single set of χ-data tests the relations on
both sides, since on lifts over the identity such an orbit product is the
product of the quadratic signs. The same test on the quotient of two outputs
over a common point detects their equality.

For every genuine character $θ$, the pullback $θ\circ g$ is genuine.
When $θ$ is given by χ-data, its pullback is given by `π.inflate χ`.
For ζ-data the ordinary character is pulled back along $f$ on rational
points, and the result is given by `π.inflate ζ`. The last equality spells
out the effect of twisting $θ$ by this ordinary character. The formulas
are conditional on the indicated continuous characters satisfying their
evaluation rules. `CharacterFormulas` gives those characters for continuous
data. At $f=1_S$ the two pullback identities specialize to the comparisons
on pp. 1267 and 1274.
