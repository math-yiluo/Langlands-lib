# Restriction of the stable target to a Levi product: proof

`Langlands.Endoscopy.Tempered.leviTargetRestriction` proves
[`LeviTargetRestrictionStatement`](LeviTargetRestrictionStatement.md) in all twelve universe
parameters `b`, `e`, `k`, `v`, `y`, `u`, `v₀`, `w`, `i`, `g`, `r` and `o`, for the type
exactly as stated there. It proves both conjuncts: the normalization of an ordered pair of
packet sums, and the two assertions about a finite list of factors (the value of
`leviTarget` on pure tensors and the identity on every product test after extension by
zero). The sources (AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.6 pp. 22–23, §1.10 p. 30, Lemma 6.3.1
pp. 106–107 and Remark D.2.2 p. 182) and the meaning of the hypotheses are on the statement
page. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Notation

Write $\otimes_i f_i$ for `SchwartzBruhat.piTensor f`, the function
$x\mapsto\prod_i f_i(x_i)$, and $\Theta_\tau$ for `Character.distribution`. For the open
embeddings $\delta_i\colon Z_i\cong U_i\subseteq Y_i$ write $E_i$ for
`chartExtension (hU i) (δ i)`: the test $f_i$ on $Z_i$ goes to the function on $Y_i$ equal
to $f_i(\delta_i^{-1}(y_i))$ on $U_i$ and to $0$ off $U_i$. Write $E$ for
`productExtension U hU δ`, the same construction for the chart
`productOpenChart U δ` of $\prod_i U_i\subseteq\prod_i Y_i$.

## Extension by zero of a pure tensor

The auxiliary theorem `productExtension_piTensor` states, for any finite family of open
embeddings $\delta_i$ into Hausdorff spaces $Y_i$ and tests $f_i$ on $Z_i$,

$$
E(\otimes_i f_i)=\otimes_i E_i(f_i).
$$

It is checked at each point $y$ of $\prod_i Y_i$, using
`SchwartzBruhat.extendZero_apply_of_mem` and `SchwartzBruhat.extendZero_apply_of_not_mem`.
If every coordinate $y_i$ lies in $U_i$, the inverse of `productOpenChart U δ` sends $y$ to
the tuple $(\delta_i^{-1}(y_i))_i$, so both sides equal $\prod_i f_i(\delta_i^{-1}(y_i))$.
Otherwise the left side is $0$, and some coordinate $y_i$ lies outside $U_i$; the factor
$E_i(f_i)(y_i)$ of the right side is then $0$, so the product vanishes too
(`Finset.prod_eq_zero`).

## The ordered pair

By definition `packetAtZero B P R` is $t_P^{-1}$ times `barePacketAtZero B P R`, where
$t_P$ is `(B.C.kind P.group).index`. The tensor `Distribution.tensor` is bilinear
(`Distribution.tensor_smul_left`, `Distribution.tensor_smul_right`), so the tensor of the
two `packetAtZero` distributions is $t_P^{-1}t_Q^{-1}$ times the tensor of the two bare
sums. Since $\mathbb C$ is commutative, $(t_Pt_Q)^{-1}=t_P^{-1}t_Q^{-1}$ (`mul_inv`), which
is the scalar on the left side. The first conjunct is closed by `simp` with these rewrites.
Lean's totalized inverse makes this hold even for a zero index.

## Pure tensors for a finite list of factors

Let $D_i=\sum_a q_{i,a}\Theta_{\tau_{i,a}}$, as in the statement. The term of `leviTarget`
at a tuple $a$ is $\bigl(\prod_i q_{i,a_i}\bigr)\Theta_{\boxtimes_i\tau_{i,a_i}}$ with the
product Haar measure. The proof rewrites that character as the twisted character with the
identity operator (`twistedDistribution_one`) and writes the identity of the finite tensor
product as `PiTensorProduct.map` of the identities (`PiTensorProduct.map_one`). Then
`twistedDistribution_external_piTensor` evaluates it on a pure tensor:

$$
\Theta_{\boxtimes_i\tau_{i,a_i}}(\otimes_i f_i)=\prod_i\Theta_{\tau_{i,a_i}}(f_i).
$$

So the term at $a$ is $\prod_i q_{i,a_i}\Theta_{\tau_{i,a_i}}(f_i)$
(`Finset.prod_mul_distrib`). Expanding the product of finite sums by `Fintype.prod_sum`,

$$
\prod_i D_i(f_i)=\sum_a\prod_i q_{i,a_i}\Theta_{\tau_{i,a_i}}(f_i),
$$

which is `leviTarget κ q τ ha` $(\otimes_i f_i)$. This proves the first assertion about
the finite list of factors; the proof records it as `he` and reuses it below.

## All product tests

Assume the hypotheses $T(\otimes_i h_i)=\prod_i F_i(h_i)$ for all tests $h_i$ on $Y_i$, and
$D_i(f)=t_i^{-1}F_i(E_i(f))$ for all $i$ and all tests $f$ on $Z_i$. Both
$(\prod_i t_i)^{-1}\,(T\circ E)$ and `leviTarget κ q τ ha` are $\mathbb C$-linear maps on
the tests of $\prod_i Z_i$, and pure tensors span that space
(`SchwartzBruhat.span_piTensor`). By `LinearMap.ext_on` it suffices to compare them on a
pure tensor $\otimes_i f_i$. By `productExtension_piTensor`, the hypothesis on $T$ and the
pure tensor formula, the comparison becomes

$$
\Bigl(\prod_i t_i\Bigr)^{-1}\prod_i F_i(E_i(f_i))=\prod_i t_i^{-1}F_i(E_i(f_i)),
$$

after substituting the hypothesis on $D_i$ in the right side. This holds by
`Finset.prod_mul_distrib`, `Finset.prod_inv_distrib` and `Nat.cast_prod`. Evaluating the
resulting equality of linear maps at an arbitrary test $g$ gives the second assertion.
