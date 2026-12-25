# Proof of the regrouping of the proper terms

In the notation of `LeviRegrouping`, `LeviProjection.sum_column` first commutes the two finite sums over $t$ and $l$. For fixed $l$, `Finset.sum_fiberwise` partitions the ambient parameters by the image $u$ of $t$ under the projection. At an elliptic $u$ the index is nonzero. The factorization in `endoscopicIndexLaws` gives

$$i(m,t)=i(m,u)i(n(l,u),t).$$

This is the coefficient identity $i_{\tilde M}(\tilde G,\tilde G'(t))=i_{\tilde M}(\tilde L,\tilde L'(s))\,i_{\tilde L'(s)}(\tilde G,\tilde G'(t))$ checked in Mœglin–Waldspurger, vol. 1, II.2.5, p. 266, when the pairs are grouped by the Levi space and the image of the parameter. At a nonelliptic $u$ the extension by zero on the left and the vanishing coefficient on the right agree. This proves the finite identity in any complex module, including when the parameter set is empty.

Apply this at a distribution $\delta$ in the neighborhood where the elliptic fibers have been identified. Each such fiber gives $J_l(h_l(u)(\delta))$. Linearity moves $J_l$ outside the sum over $u$, leaving precisely the proper Levi sum $P$. This proves the comparison of proper terms in `leviRegroupingLaws` and permits their replacement for each test.

For the subtraction in Mœglin–Waldspurger, vol. 1, II.2.5, split off $e$ from the finite sum. `LeviProjection.column_identity` gives its full contribution because the factor is one and all its images are elliptic. The remaining sum agrees locally with $Q$. Thus $R(\delta)=\sum_l X(e,l)(\delta)+Q(\delta)$ near the classes. Intersect this neighborhood with the two neighborhoods for a fixed test and subtract the expansions. The maximal term remains supported on the given classes by closure of the support subspace under subtraction.
