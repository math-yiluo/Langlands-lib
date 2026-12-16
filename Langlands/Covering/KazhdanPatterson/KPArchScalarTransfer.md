# Comparison at scalar matrices

`MatchesCenter T` means that for every $a\in K^\times$ and spherical test $f$ at $v$, the value of the transfer at the corrected star coordinate of $aI_2$ equals
$$
   n^{-\mathrm{mult}(v)} f(aI_2).
$$
The trace $2a$ is nonzero, so `kpRankTwoTraceSigns` is defined even though the central matrix is singular for the Weyl discriminant. The predicate concerns these signed lifts of rational scalars.

The factor follows directly from the archimedean formulas. The scalar is the triangle with repeated diagonal and zero off-diagonal entry. Its normalized excess is zero, and the logarithmic radius is multiplied by $n$ on taking powers. Thus `radialTransfer_scalar` evaluates the radial density at zero, where `powerJac_zero` gives $n^2$. At a real place the degree is two in the even case. The squared triangle in `halfTransfer_triangle` has normalized trace two and skew zero. The half weight there is $1/2$, giving `halfTransfer_scalar`. Both computations use `eq_profile` for the original bi-unitary function, so the argument works for all phases of the scalar.

`MatchesCenter.of_real` and `MatchesCenter.of_complex` pass these computations back to the completion via the matrix isomorphisms. They apply `real_star_transfer` and `complex_star_transfer` at the identity conjugator. At a complex place `kpRankTwoTraceSigns_complex` identifies the required sign with one. The real formula includes the sign correction for negative trace. Neither step requires regular semisimplicity.
