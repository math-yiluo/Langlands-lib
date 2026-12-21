# The target of a product of smooth Weyl operators

The representative in the operator of AGIKMS v3 §1.7 (pp. 24–25) matters when multiplying the operators in §2.3 (p. 41). For a `SmoothModel.Product` with $w=baz$ and $z\in M_P$, the pointwise formula of `ArchimedeanWeyl` has a final action by $\sigma(z^{-1})$. This module constructs the map on induced spaces represented by that action.

`Product.split_eq` identifies the split maps for $w$ and for $b a$. The split exponential commutes with $z$ and its logarithmic coordinate is a left inverse. On the zero Levi, conjugating by the three representatives gives

$$
 (w^{-1}mw)z^{-1}=z^{-1}a^{-1}b^{-1}mba.
$$

These two identities prove the section law after applying $\sigma(z^{-1})$ to a section induced from the twice transported representation. This continuous linear map preserves smoothness by applying it to each word of right derivatives. It commutes with left translation on the argument, giving `Product.align` into the space induced from the representation transported by $w$.

`Product.eq_align_comp` now promotes the value formula to equality of intertwiners. It uses the same hypotheses on the multiplication chart, quotient measures and absolute convergence as `Product.eq_comp`.
