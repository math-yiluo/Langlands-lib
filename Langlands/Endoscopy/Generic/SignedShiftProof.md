# Proof of the signed shift identities

`signedShift` proves `SignedShiftStatement`. The two antidiagonal factors
in `signedAdjoint_entry` select the reversed transposed entry and multiply
it by $(-1)^{i+j}$ with zero-based indices. The reversal preserves strict
upper positions and also the first subdiagonal, where the sign is negative.
This gives both the skewness of the shift and commutation with projection.
Idempotence follows at each entry.

`SplitBC.Principal.power` locates the nonzero entries of $Z^k$ exactly
$k$ places below the diagonal. Thus $Z^k$ has a nonzero entry in column
zero for $k<n+1$ and vanishes otherwise. `SplitBC.Principal.commute_poly`
expresses a commuting matrix as a sum of multiples of these powers, so it
has zero strictly upper projection.

In the trace of $ZX$ the first diagonal entry is zero and each subsequent
entry is a single entry of $X$ on the first superdiagonal. This gives the
adjacent-entry formula and the vanishing on the kernel of the projection.
For the commutator identity expand each adjacent entry of both products.
The summation index $k$ satisfies exactly one of $i<k$ and $k<i+1$.
This places the same summands on both sides of the identity.
