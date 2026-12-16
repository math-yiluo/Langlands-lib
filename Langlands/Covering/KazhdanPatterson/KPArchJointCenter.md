# Scalar comparison for the joint transfer

For $a\in K^\times$, `jointStarScalar C he a` assembles the infinite star coordinates of $aI_2$ with the signs `kpRankTwoTraceSigns`. The signs use the nonvanishing trace $2a$.

Suppose every matching operator in the family $T$ satisfies `MatchesCenter`. Then for every joint spherical test $f$, `jointTransfer_scalar` gives
$$
  (T f)(\operatorname{jointStarScalar}(a)) = n^{-[K:\mathbb Q]} f((aI_2)_{v\mid\infty}).
$$
This follows from `jointTransfer_assembly` by replacing one local weighted evaluation at a time. The finite induction `prod_slice` inserts the substituted coordinate at each new place, uses the equality for that slice with all other arguments fixed, and moves the resulting scalar outside. The slice condition in `IsJointSphericalTest` permits this step without a tensor factorization of $f$. The product of the inverse powers of $n$ is evaluated using `InfinitePlace.sum_mult_eq`.

`exists_signedTransferData_center` chooses the local operators using `nonempty_triangleMatchingWithCenter` in real and complex models. The operator at the distinguished place is taken from such a matching for the specified model itself. Consequently `SignedTransferData.scalar_value` applies to the same signed test as the regular orbital and repeated-eigenvalue integral formulas. The scalar identity is confined to the archimedean component of the transfer.
