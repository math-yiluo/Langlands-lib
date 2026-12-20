# Cuspidal support at the terminal step

The terminal step of the support calculation for AGIKMS §5.4 uses a
representative whose proper Jacquet modules vanish. `D.PointCuspidal e π`
expresses this condition on the pullback of the chosen representative
along the topological group isomorphism `e` of a rational chart `D`. It
is `IsCuspidalFor` for the actual standard parabolics indexed by proper
subsets of the simple roots, with the canonical semidirect decompositions
and closed unipotent radicals.

`cuspidal_index` rules out every proper index of a cuspidal series
containing a cuspidal irreducible. The cuspidal decomposition of the
whole smooth category and the exclusion theorem for proper induction
exclude a nonzero cuspidal subquotient of that induction. Irreducibility
supplies nonzeroness. This argument applies directly to the subquotient
in the definition of the series.

Consequently `series_eq_univ_of_cuspidal` forces full support for the
pullback. The rank formula at the full index leaves the split torus rank
minus the number of simple roots. `centerRank_eq` identifies this
difference with the rational character rank of the group by the relative
simple root basis and the relative rank identity. `rank_cuspidal` gives
this rank for the chart and for the connected branch of the packet
operators. `models_rank_cuspidal` also gives it directly for the rational
model with any Haar measure, for use on a connected component.

`PacketTable.Operators.rank_cuspidal_zero` uses semisimplicity of the
represented group to deduce zero. The general formula retains the
contribution of a split center. Application to a disconnected group
requires a comparison of its rank with the rank of a cuspidal constituent
on the identity component.
