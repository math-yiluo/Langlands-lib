# Removal of the rank-one wall for locally integrable densities

On a product of open sets in a finite dimensional real space and the real line,
`rankOneNormalMultiplier` multiplies a real test by $\chi(tq)$, where $q$ is the
last coordinate and $\chi$ is smooth. This is a specialization of the local
scalar multiplier to the normal variable.

`eq_ofFun_of_rankOneWallEigen` concerns a complex distribution $S$ satisfying
$S(k R f+B f)=\lambda S(f)$, where $R=4q\partial_q^2+2\partial_q$, $k$ is real
and nonzero and $\lambda$ is complex. The continuous real linear operator $B$
preserves supports and commutes with powers of $q$ and normal multipliers.
Suppose a density locally integrable on the whole box represents $S$ on tests
supported away from $q=0$, relative to a measure giving that wall mass zero.
Then it represents $S$ on all tests.

The proof derives the hypothesis of `eq_of_rankOneWallEigen` by a cutoff
calculation. For $g=qf$ and $s=nq$, the product rule gives

$$
R(g\chi(nq))=(Rg)\chi(s)+g'\,8s\chi'(s)
   +f\,(4s^2\chi''(s)+2s\chi'(s)).
$$

Choose a compactly supported smooth bump equal to one near zero. The test
$g-g\chi(nq)$ and its images under both operators have support off the wall.
The equation therefore holds for the density on this difference. Each error
term is a fixed test times a bounded compactly supported profile at $nq$.
Dominated convergence gives the equation on $g$ and wall uniqueness gives the
claim. This argument assumes local integrability across the wall.
