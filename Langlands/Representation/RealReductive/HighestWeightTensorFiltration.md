# Central operators on a highest-weight tensor product

Let \(m\) be a cyclic highest-weight vector of weight \(\nu\), and let \(b_i\) be a finite weight basis of the other factor, of weights \(\eta_i\). For a set \(S\) of basis indices, `highestWeightTensorSpan` is the enveloping span of the \(m\otimes b_i\) with \(i\in S\). The span for all indices is the full tensor product. The tensor Lie action and cyclicity of \(m\) give this from the inclusion of all \(m\otimes f\) in the span.

Order the basis indices by the real part of weight evaluation at the chamber element. A positive root operator on \(b_i\) takes values in the span of basis vectors with strictly greater evaluation. In the quotient by the enveloping span of those indices, the image of \(m\otimes b_i\) is killed by the positive root spaces and has weight \(\nu+\eta_i\). The highest-weight central character therefore gives the scalar on that image.

For any upper set of indices, remove an index of minimal evaluation. The difference between a central operator and the shifted scalar for that index maps the original enveloping span into the smaller span. This follows on the selected generators and then on their orbits because the operator is central. Induction gives `aeval_prod_sub_highestWeightCharacter_eq_zero`, the annihilating polynomial with one shifted scalar factor for each basis vector.
