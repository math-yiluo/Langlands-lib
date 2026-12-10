# Linear vector fields acting on distributions

For \(A\) a continuous real endomorphism of a finite-dimensional
real normed vector space, `linearFieldDistributionAction A`
precomposes a distribution on an open set with the transpose test
operator
\[
f\longmapsto -df(Ax)-\operatorname{tr}(A) f.
\]
The resulting distribution has support contained in the original
support. The action is complex-linear on complex-valued distributions
with real tests.

The actions associated with commuting maps \(A,B\) commute. The test
calculation uses symmetry of the second derivative and \(ABx=BAx\).
In particular `eulerDistributionAction`, associated with \(A=1\),
dilates the entire ambient space and commutes with every linear
field. On a reductive Lie algebra, the Euler field in Wallach,
*Real Reductive Groups I*, §8.3.7, p. 300, corresponds to
`linearFieldDistributionAction` for the projection onto the derived
summand. This projection is the identity in the semisimple case.
