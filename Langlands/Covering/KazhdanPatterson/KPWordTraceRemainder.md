# Removing regular elliptic classes from labelled word traces

For a finite family of class terms at a cutoff, `KPClassCutoff.elliptic` sums just the regular elliptic classes. `KPClassCutoff.remainder` sums all other classes, including the singular ones, and subtracts the entire complementary diagonal. `value_eq` splits the cutoff value into these two parts. If the two cutoff values tend to $L,T$ and the elliptic parts eventually agree after multiplying the ordinary one by $a$, `remainder_limit` gives

$$
\lim_i (R_{\rm cov}(i)-a R_{\rm lin}(i))=T-aL.
$$

## Labelled test operators

`KPTraceCoverData.traceTest_remainder_limit` applies this calculation to the two class families in `KPWordClassPeriods` for the same Hecke word, real label and measurable compact windows. The windows must eventually contain the image of every compact set in the norm-one group. Applying this to singletons gives pointwise convergence of the complementary indicators to zero. Finiteness of the ordinary period measure gives the convergence in measure needed for both labelled trace limits.

The comparison assumes the summed orbital identity at each regular elliptic root, with the normalization in the theorem. Its ordinary multiplier is $a$ times the product of the period Haar factor and `kpLinearNormalization`. The covering multiplier is the inverse of the ratio of `coverSplitScale` to the product of `selectedCoverMass` and `traceProductScale`. The covering word test is anti-genuine by the corresponding properties of `selectedWordKernel` and `coverSplitKernel`. The eventual equality of weighted regular elliptic contributions follows from `KPTraceCoverData.elliptic_period_comparison`.

## Spectral corrections

Suppose the same remainder difference tends, for each word, to $a(H+J)-(G+W)$, with $H,G$ proper block expansions and $J,W$ diffuse expansions at a common outside place. By uniqueness of limits, `KPMixedBlockIdentity.of_remainder_limit` gives $T+G+W=a(L+H+J)$. The existence of such a spectral description of the remainders is a hypothesis.
