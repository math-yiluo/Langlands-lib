# Opposite products from local coefficients

This is a sufficient condition for the opposite product used in the
nonarchimedean normalization of AGIKMS v3, §1.7 and Theorem 1.8.1.
The comparison is motivated by Arthur (2013), §2.3, pp. 82–83,
(2.3.8)–(2.3.10) under the hypotheses of Proposition 2.3.1. It uses
separate local coefficient inputs in the two orientations.

Let $A:I_P\to I_Q$ and $B:I_Q\to I_P$ be meromorphic entries, with
flat pictures for both induced spaces. `OppositeCoefficients` requires
analytic tests $u,v$ on flat sections and comparisons
$$
a\,v(Af)=u(f),\qquad b\,u(Bg)=v(g).
$$
Each comparison has its own connected continuation domain containing a
neighborhood of zero, with accumulating tests as in `UniformFunctional`.
Assume $u_0$ is nonzero and $abc=1$ along a set accumulating at zero,
where $c$ is the proposed product scalar, meromorphic on the line.

`OppositeCoefficients.products` obtains $u(BAf)=c\,u(f)$ uniformly
near zero off the center. Extend a section detected by $u_0$ to a
flat section. Its coefficient remains nonzero near zero. On a further
set accumulating at zero assume $I_P$ is admissible and irreducible
and $I_Q$ is irreducible. `compositions_of_coefficient` gives both
scalar operator identities there. The global denominator of each
composition and `MeromorphicEntry.scalar_onDense` give a common dense
open set where $BA=c\,\mathrm{id}$ and $AB=c\,\mathrm{id}$. No
irreducibility at zero is used.

`Lift.JacquetLine.oppositeCoefficients` specializes the tests to the
actual Jacquet functionals. On the common-Levi target, `pulledTarget`
composes the target functional with the left translation by the Weyl
representative. Membership of the representative in the compact subgroup
ensures that this translation preserves flatness. In the forward
equation `normalizedOperator` is applied to the unnormalized family with
multiplier one. The reverse entry acts directly from the pullback to
the source. The construction assumes both unnormalized coefficient
identities, nonvanishing, scalar compatibility and the stated generic
representation conditions. It leaves the computation of the two local
coefficients to the particular application.
