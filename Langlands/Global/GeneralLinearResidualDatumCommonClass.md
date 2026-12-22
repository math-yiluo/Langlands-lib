# A common inducing class for exponential packet evaluations

Let $F$ be a number field with compact additive adele quotient. For a cuspidal datum $S$ with block sizes $d_i+1$, `HasDatumPacketEvaluation.common` proves that a fixed Hilbert vector evaluating the projected translates by the character of $s$ forces `HasCommonDatumClass F S`. Thus every pair of blocks has the same positive rank and cuspidal isomorphism class. The result concerns the inducing realizations before twisting by the exponents. It imposes no regularity or ordering assumption on $s$.

## Height directions

`IsLabelHeight L y` means that the real displacement $y$ is constant on the fibres of a label map $L$. This condition tests the symmetries left by `HasLabelSupport` in the Gram formula. For a real centre $u$ write $A=\sum_j u_j y_j$. A label-preserving permutation fixes $y$, so reindexing gives the same slope $A$ on the target side of its Weyl integral. All other terms have zero averaged kernel.

For a positive slope, the ray bound of `GeneralLinearResidualDatumRayBounds` now gives a uniform bound for the self-pairings. Indeed the two exponential factors cancel in every contributing term. Pairing against a fixed point of the ray gives a bound by a constant times $e^{-tA}$. The Gram pairing is unchanged when exchanging the two ray parameters and negating both, since the permutation can be removed from the translated character. Together these facts contradict an exponential evaluation by `HasDecayingGramRay.not_exponential`. Applying the argument to both $y$ and $-y$ proves `HasLabelSupport.slope_eq_zero`.

## Separating classes

The initial Gram identity and `exists_labelSupport` apply simultaneously for all real centres with sufficiently large ordered gaps. Given any vector $v$ in the weighted centre hyperplane, the ordered path construction gives $u$ with gaps large enough that both $u$ and $u+v$ satisfy the threshold. Subtracting their zero slopes proves `HasDatumPacketEvaluation.label_slope_eq_zero` on the entire hyperplane.

If $i$ and $j$ had different labels, take $y$ to be the indicator of the label of $i$. The vector $(d_j+1)e_i-(d_i+1)e_j$ belongs to the hyperplane, and its slope against $y$ equals $d_j+1>0$. This contradiction proves the common class assertion.
