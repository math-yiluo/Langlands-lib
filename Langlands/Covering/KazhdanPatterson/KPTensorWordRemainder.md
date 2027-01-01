# Remainders for matched word kernels

The two results in `KPTraceCoverData.SectionKernelPair` specialize the class comparison of `KPWordTraceRemainder` to products of matched local tests. Assume the rank is at least two, Mezo's first assumption, tame places and uniformizers outside a nonempty finite set $V$, and continuous completion isomorphisms fixing the number field. Use a pair of smooth compact kernels satisfying `SectionKernelPair` at infinity. At every place of $V$ take a linear and an anti-genuine covering Schwartz–Bruhat test satisfying `KPLinearOrbitalMatch`.

## Orbital comparison

`word_relation` gives `KPSectionOrbitRelation` with scalar one for every inserted word and every rational matrix whose $n$-th power is regular elliptic. Its tests are the ordinary split average of the linear word kernel and `coverSplitKernel` of the selected covering word kernel. The measure on the norm-one group is the transport of Haar measure by `normOneAdelicHomeomorph`.

`SectionKernelPair.selected` supplies the two tensors. The identifications `KPSectionTensorPair.linear_word_kernel` and `tameWordFactors.tensor` let us apply `KPSectionWordData.relation` to the actual word kernels. On the ordinary side the adelic coordinate change cancels its inverse in the split integral. On the covering side `kpSectionSplitScale_cancel` gives the scalar $1/n$. Moving this inside the projected orbital integral and then inside the split average gives exactly the normalization of `coverSplitKernel`.

## Trace difference

Let $w$ be `coverSplitScale` divided by the product of `selectedCoverMass` and `traceProductScale`. Write $s_0$ for `periodHaarFactor` times `kpLinearNormalization` and define `KPTraceCoverData.tensorWordScale` by

$$a=\frac{w^{-1}}{n s_0}.$$

For the compatible projection measure, finite volume period model, nonzero invariant finite quotient measure, central labels and exhausting compact measurable windows of `traceTest_remainder_limit`, let $P$ and $Q$ denote `kpLinearWordClassPeriods` and `coverWordClassPeriods`. Then `remainder_limit` proves

$$Q.\mathrm{remainder}(i)-a P.\mathrm{remainder}(i)\longrightarrow T-a L,$$

where $T$ is the operator trace of the covering word composed with `traceTest` and $L$ is `kpLinearRestrictedWordTrace`. Each remainder includes the nonelliptic classes and subtracts the complementary diagonal. The conclusion concerns the difference and does not assert convergence of either remainder separately.

Indeed `kpElliptic_power_iff` permits the orbital comparison for every regular elliptic root. Summing over the scalar roots by `kpRootOrbitalSum.of_section` introduces the factor $n$. Positivity of the Haar factors gives $s_0\ne0$, so $a s_0 n=w^{-1}$. This supplies the orbital hypothesis of `traceTest_remainder_limit`.
