# Matrix support at an elementary left factor

`HasRadicalProduct` records the homeomorphism of intertwining radicals and
its compact level condition from `PrincipalSeriesSphericalInduction`.
`FactorsRadical` says that such a product exists whenever the two subgroup
inclusions of `PrincipalSeriesReducedStep` hold.

The module derives the inclusions from the elementary left descent condition.
Write $n=s n'$ for the permutation representatives, with $s$ the elementary
reflection at an entry $e$. Suppose the inverse permutation of $n$ reverses
$e$. A nonzero off-diagonal entry of the intertwining radical $U_m$ of a
permutation representative is an upper triangular pair reversed by $m^{-1}$,
by `mem_intertwiningRadical_perm` in `PrincipalSeriesMirrorPermutations`.

* Every pair supporting $U_s$ is reversed by $s$ since $s$ is involutive.
  By `reversed_pairs` in `PrincipalSeriesElementaryReflections` it is also
  reversed by $n^{-1}$, so $U_s$ lies in $U_n$.
* A nonzero entry below the diagonal of $s u s^{-1}$ for $u\in U_{n'}$
  would come from a pair above the diagonal reversed by $(n')^{-1}$.
  The corresponding upper pair in the conjugated coordinates would be
  reversed by $s^{-1}$ and hence by $n^{-1}=(n')^{-1}s^{-1}$, contradicting
  that first reversal. Conjugation permutes the diagonal ones, so
  $s U_{n'} s^{-1}$ lies in the upper unipotent subgroup.

Thus `IsElementaryEntry.radicalProduct` gives the product with level
compatibility under the `FactorsRadical` hypothesis on the left factor.
