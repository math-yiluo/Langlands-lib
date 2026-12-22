# Computing the ordered target on connected tests

`orderedBlocks` proves `OrderedBlocksStatement`. The proof first restricts a single packet occurrence to the identity component, then computes the tensor of the two packet distributions on tests of the product of the two components, and finally constructs the block model for a smooth realization. Write $H_L,H_R$ for the two identity components and $q_L,q_R$ for the two factor indices.

## The two restrictions

In `factor_trace`, `cosetRestriction` at the identity coset gives the character of the restriction to $H_L$ with respect to the pulled-back measure `restrictedHaar`, evaluated on a test of $H_L$ extended by zero. Apply `twistedDistribution_eq_sum_diagonal` with the identity operator. The total resolution of the splitting justifies the sum over its pieces. Each diagonal block is the identity by the retraction property. Transport it by the tag equivalence with `twistedDistribution_eq_of_equivalent` and use `twistedDistribution_one` to get the ordinary character of the selected representation.

For `packet_trace`, the Arthur element is zero, so every pairing is evaluated at zero and equals one. Summation over the dependent pairs of occurrences and pieces gives the selected characters with repetitions and a single inverse index. Writing $\Theta_L$ for `packetAtZero` of the factor and $\operatorname{ext}$ for extension by zero from $H_L$,

$$
\Theta_L(\operatorname{ext} f)=q_L^{-1}\sum_{x\in\mathrm{Pieces}}\Theta_{C_{\mathrm{label}(x)}}(f).
$$

## The product

`extend_tensor` shows that extension by zero from $H_L\times H_R$ agrees on tensors with the tensor of the two extensions. This follows by evaluation inside both subgroups and by vanishing elsewhere. `ordered_trace` expands an arbitrary Schwartz–Bruhat test into a finite sum of tensors (`SchwartzBruhat.exists_tensor_expansion`). It evaluates the full tensor distribution using `Distribution.tensor_apply_tensor` and the two restriction formulas. On each ordered pair of pieces `Generic.externalTrace` gives the same finite sum of products of character evaluations for the external representation. Interchanging the finite sums proves the identity, including the product $(q_Lq_R)^{-1}$ of the two inverse indices.

`count_product` writes each count as a sum of indicators. The indicator for an ordered tag pair is the product of the two indicators, so the number of pairs of pieces with tags $(j,k)$ is $n_L(j)n_R(k)$. The public lemma `TablePlace.ordered_packet_value` regroups `ordered_trace` by these tags. For any two parameters of a packet table with zero Arthur elements, packets at them and factor selections for both, it gives

$$
\sum_{(j,k)}(q_Lq_R)^{-1}n_L(j)n_R(k)\,\Theta_{C_j\boxtimes D_k}(t)
 =(\Theta_L\otimes\Theta_R)(\operatorname{ext} t),
$$

where the right side is the tensor of the two `packetAtZero` distributions on `pairExtension` of $t$ in the chart inverse to `pairChart`.

## The localized model

For a product test $t$, pull it back along $\mathrm{pairChart}\circ\delta$ and choose $\chi(t)$ using the hypothesis that every smooth test is realized, so the evaluation identity holds by construction. `chart_extension` shows that the extension of this pullback in the chart $\delta$ equals the extension of $t$ in the chart inverse to `pairChart`, since $\delta(\delta^{-1}y)=y$.

For `StableBlocks` use the ordered pairs of pieces as the block indices, their two tags as the product tag, and coefficient one on each pair. `count_product` gives the grouping relation: the number of pairs with tags $(j,k)$ equals $m\,w_m(j,k)$ because $m$ is nonzero. `scalarAction` constructs the finite-rank model of the trace sum on these pieces. Its trace identity follows from the target distribution identification, `chart_extension` and `ordered_trace`, with the weight $(q_Lq_R)^{-1}$ on every pair.
