# Transfer of continuous rows across outside Haar choices

`kpCoverHaarRows` proves `KPCoverHaarRowsStatement`. The argument first compares the operators on the full space. It then uses the given initial continuous data to produce the rows of the scaled complementary integral.

## Cancellation at each place

`kpTraceCornerLetter.integral_haar` integrates a normalized double coset with a conjugation-invariant coefficient against a vector-valued function. By `kpTraceCornerLetter.doubleCoset_apply`, taking the adjoint replaces the representative by its inverse and leaves the coefficient unchanged. The test contains the inverse mass of the compact open $U$. For $\mu=a\eta$, uniqueness of Haar measure gives $a>0$. Changing measure in the Bochner integral gives the factor $a$, while $\mu(U)^{-1}=a^{-1}\eta(U)^{-1}$ cancels it. This identity uses the integral with Lean's convention on nonintegrable functions.

`kpLocalHeckeOperator.doubleCoset_haar` applies this identity to each orbit of right translation. `kpDiscreteWordOperator.doubleCoset_haar` compares the two lists of operators entry by entry and takes their products in the same order. Neither step needs commutativity of the operators. The standard test at a tame place has precisely this form, with the lift of the powered diagonal tuple and the real ratio of half moduli. Thus the product for the prescribed measures agrees with `jointTameOperator` on every list.

## Complementary cells

The normalized action formula in `KPCoverWordCellProof` identifies $J$ with the quotient convolution for the normalized split average by equality on vectors. The split anti-genuineness lemma in `KPRankTwoRegularSupportProof` applies to this average. Consequently `CoverPeriodModel.cellRemainder_eq_continuous` replaces the projection onto the complement of the genuine discrete spectrum by the genuine continuous projection inside the convolution, with the entire outside word acting on the left.

Use the given cells, the period model's volume and the inverse images of the ordinary cutoffs. The measure-preserving property `periodProjection_preserving` identifies the omitted masses. `ContinuousLineData.scaled` now provides the common pair of transforms with scale `jointMomentScale`, which is nonzero on every word. The density, exterior function, two numerators and unweighted truncation expansion are exactly those supplied for $J$. This retains the first numerator before passage to a spectral limit.
