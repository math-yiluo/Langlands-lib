# Outside Haar measures and the continuous covering cells

`KPCoverHaarRowsStatement` concerns a twist-zero cover of rank two and a finite set $V$ of places containing the exceptions to tameness. The local Haar measures $\mu_w$ for $w\notin V$ may be chosen independently. Write $T_\mu$ for the ordered product of operators attached to the `kpCoverStandardTest` letters, including their adjoints.

* For **every** finite list of letters, $T_\mu$ equals the operator `jointTameOperator` for the same list. This equality acts on the whole automorphic Hilbert space. It has no hypothesis on a kernel or spectral expansion.
* Fix a continuous compactly supported anti-genuine kernel $k$ and let $J$ be its full convolution multiplied by $c/n$. Here $c$ is the Haar scalar for the product of the split and quotient measures transported to the full cover, relative to the covering Haar measure. On the finite-volume period model, let $D(r)$ be measurable cutoffs on the ordinary quotient whose omitted mass tends to zero. Suppose `ContinuousLineData` is given for $J$ and these cutoffs. For any choice $p$ of period cells, the family
  $$
    (r,l)\longmapsto M(l)\,\mathrm{cellRemainder}_p
       (T_\mu(\mathrm{tameLetters}(l))J,D(r))
  $$
  satisfies `KPCellLineRows` with the original spectral parameters and first crossed numerator. Here $M$ is `jointMomentScale`.

The common ambient hypotheses include compatibility of the covering period measure with projection and the specified choices of quotient and cutoffs. The second assertion retains the row and truncation hypotheses for the single base operator. It does not construct the Eisenstein transforms.

## Origin

The covering term of `KPRankTwoRegularCellBalanceStatement` uses arbitrary outside Haar measures. `ContinuousLineData.scaled` uses the fixed measures of `jointTameOperator`. The inverse mass in `Hecke.HeckeAlgebra.Corner.doubleCoset` suggests the first identity. The second follows by passing to the genuine continuous projection as in `CoverPeriodModel.cellRemainder_eq_continuous` and using the common rows for the scaled word operators. This gives the covering input to `KPCellWeylBalanceStatement` with the same normalization as the regular cell comparison.
