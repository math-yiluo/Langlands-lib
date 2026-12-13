# Determining the reducibility exponent by a maximal Jacquet module

`kpCuspidalLiftExponentReduction` proves the implication
`KPCuspidalLiftExponentReductionStatement`. It follows the two-term
segment argument in J. Zou, *Local metaplectic correspondence and
applications*, Math. Z. 305 (2023), article 43, Proposition 3.14 (3),
pp. 16–17 of 33. The comparison of cuspidal data uses the ordered
factor conclusion of `KPHeadMaximalJacquetLiftStatement`.

Identify the rank of the given genuine representation $\rho$ with the
degree of $\Delta_0$. The given character relation now has a linear head
of $\Delta_0$ as its target. `kpSegmentHeadLiftTwist` supplies the lift of
each twist $\rho\nu^t$ to every head of the segment twisted by $nt$.
This proves the second assertion and supplies a lift used in the first.

Let $x$ be any reducibility exponent. `LiftExponent.exists_pair` constructs
a genuine essentially square-integrable head $L$ whose normalized Jacquet
module for the equal two-block decomposition is a metaplectic tensor
of $\rho\nu^x$ and $\rho$, in that order. `LiftExponent.exists_linear`
uses the assumed correspondence and linear classification to obtain a
linear head for a segment $\Delta$ lifting $L$. Choose a representative
of its cuspidal base from the head relation and use the admissible Schur
lemma to obtain its scalar character.

Use the linear classification's existence clause to choose a head for
$\Delta_1=\Delta_0\nu^{nx}$. Its scalar character is the original one
multiplied by the restriction of the determinant twist to scalars, by
the twist equivalence of heads. This extra factor is trivial on the
$n$-th roots of unity by evaluating the character of exponent $x$ at
the $n$-th power. Thus the two Jacquet factors and their linear lifts
satisfy all the hypotheses in the second clause of the maximal Jacquet
lift statement.

That clause identifies the base of $\Delta_0$ with the base of $\Delta$
and the base of $\Delta_1$ with its twist by the length of $\Delta_0$.
Real twists of a cuspidal datum are injective in the parameter. Indeed,
twist an equality back by the negative of one parameter and pass to a
supercuspidal representative. The resulting self-twist has exponent zero
by `OrderedCuspidalProductTwistOne.exponent_eq_zero`. Consequently
$nx=\operatorname{length}(\Delta_0)$, and division by the nonzero cover
degree gives the claimed formula.
