# Geometric Chevalley ranks and their sum

`Langlands.AbelianScheme.ChevalleyRanksWellDefinedStatement` is an internal
step in the study of `ChevalleyRankSemicontinuityStatement`. For a smooth
commutative group scheme `P` over any scheme `S`, it asks for three properties.

* Each fibre at a geometric point has ranks `a` and `t` in the sense of
  `HasChevalleyRanks`.
* Two such pairs at geometric points with the same image agree. This also
  compares different choices of identity component and quotient at one
  geometric point.
* Each point of `S` has an open neighbourhood `U` and a natural number `d`
  such that every pair at a geometric point with image in `U` satisfies
  `t + a = d`. The image of a field spectrum is a singleton, so meeting `U`
  suffices.

The first two clauses are the corresponding clauses of
`ChevalleyRankSemicontinuityStatement`. The last isolates the dimension
calculation behind the passage between the two semicontinuity inequalities.
The sum is expected to be the smooth dimension along the identity section,
by additivity of dimensions for the geometric Chevalley quotient. This
formulation allows different sums on different open and closed pieces of
`S`. It imposes no quasi-compactness on `P`.
