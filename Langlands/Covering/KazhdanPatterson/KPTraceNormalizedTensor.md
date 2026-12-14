# Exact products of local central averages

`kpTraceNormalizedSplit` divides the original global test by a nonzero product constant $c$ and integrates along the split factor. The definition uses the inverse in the field, and the normalization theorem assumes $c\ne 0$. Linearity of both integrations cancels $c$ in the central average.

For continuous compactly supported tests the split average remains continuous and compactly supported. In split coordinates the projection of the compact support onto the first factor bounds the domain of integration uniformly, so `continuousOn_integral_of_compact_support` gives continuity. The projection onto the other factor contains the support of the average.

`exists_kpTrace_normalized_linear_tensor` and `exists_kpTrace_normalized_cover_tensor` use the measures and constants of `exists_kpTrace_linear_tensor` and `exists_kpTrace_cover_tensor`, respectively. In each case the choices work for all admissible tests and characters. Applying the support lemma of `KPTraceTensorSupport` to the global functional at the identity proves that almost every local average at one equals one. Cancellation of the constant gives the exact product identity at every restricted family. On the cover the character of the test factors on the coefficient group must cancel the restriction of the global central character.
