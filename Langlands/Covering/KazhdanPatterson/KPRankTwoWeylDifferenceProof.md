# Discrete fibres from Weyl differences

`kpRankTwoWeylDifference` proves `KPRankTwoWeylDifferenceStatement`. Write $D$ for `insertAt` at the chosen place $w$ and $q$ for its eigenvalue $({\rm tr}^2/\det-4)^2$. The limit for $DF$ is `WeylDifference.limit` from `KPRankTwoWeylDifferenceIntegral`, which also gives the limit for $DG$.

For an affine comparison with constant $B-T$, take the same linear combination of the three wordwise limits as in $D$. The resulting comparison of $DT+DF$ with $DB+nDG$ has zero constant term. By `compare_of_cutoff`, if $t,u$ are the line traces occurring as constants of $DF,nDG$, then
$$
 DT+t=DB+u.
$$
`insert_line` multiplies the densities for $B$ by $q$, preserving absolute integrability by `weight_series`. Thus $DT=DB-(t-u)$ is a line trace as well.

For a pair $y(w)$ with distinct entries, $q(y(w))$ is nonzero because $({\rm tr}^2/\det-4)\det$ is the square of the difference of the entries. Divide the line trace $DT$ by $q(y(w))$. Applying the word identity term by term to the discrete expansion of $T$ gives the same normalized trace with coefficients
$$
 f_j=q(z_j(w)) e_j/q(y(w)).
$$
Their support lies in the support of $e$, so the Hermitian condition, bounds and fibre test still hold. On the selected indices, $f$ agrees with $e$ by the trace and determinant equalities whenever $e_j$ is nonzero, and both vanish otherwise. `KPDiscreteWordSum.moment` now gives the claimed signed moments. This argument requires the expansion and comparison hypotheses of the statement and makes no assertion for a fibre with repeated roots at $w$.
