# Sums of limits at a common parameter

`HasLimitSumAt` describes a unitary representation with an orthogonal
sum of $n$ irreducible unitary limits of discrete series. The limits
have one compact Cartan and one parameter regular on compact roots.
Each may have its own positive system. The Hilbert universe of the
summands is independent of that of the representation.

In a connected group, `HasLimitSumAt.hasFineInductionSum` realizes such
a decomposition of a normalized induction by fine inducing data. Apply
`exists_fineLimitSum_of_regularOnCompactRoots` to put the limits in the
universe of the initial coefficient, and `hasFineInductionSum_of_fineLimits`
to give full Levi inducing data for each term.

Consider a connected group satisfying `IsConnectedRealPoints` and a real
root triple with compact inverse Cayley Cartan $T$. Let $Q$ have the
split part of the original theta-stable Cartan. Start with one
`IsCompactRegularWall` at $\lambda$ for the inverse Cayley root.

* `hasLimitSumAt_of_wallLeviLimit` gives a sum of length two at $\lambda$
  for the zero-exponent induction of a signed wall coefficient of $Q$.
  It reindexes the pair from `exists_adjacentLimits_of_wallLeviLimit`.
* `hasLimitSumAt_of_innerInduction` applies to induction from a unitary
  coefficient of $P$ at an imaginary exponent. Assume the split part of
  $Q$ is contained in that of $P$, the regular element of $Q$ lies in
  the closed positive chamber for $P$, and the exponent vanishes on the
  split part of $Q$. Suppose the transported coefficient is induced from
  a component extension acting on the outer coroot element by the
  residual sign of the chosen wall. Suppose further that the connected
  inner induction of the component coefficient has `HasLimitSumAt` of
  length $n$ on the connected Levi Cartan at the restricted parameter.
  Then the original induction has `HasLimitSumAt` of length $2n$ on
  $T$ at $\lambda$.

For the second assertion, `exists_connectedWallTerm_of_limit` applies
`hasSignedWallLift_of_dominant` to the positive system of each inner
limit. Its dominance is part of the definition of a limit. Thus each
term acquires an ambient chamber compatible with the same scalar.
`exists_adjacentSum_of_innerInduction` then gives two terms per inner
summand. Reindexing the resulting family preserves the orthogonal sum.
