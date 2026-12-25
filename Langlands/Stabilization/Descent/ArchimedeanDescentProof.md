# Proof of the Archimedean limit and vanishing reduction

`archimedeanDescent` proves `ArchimedeanDescentStatement` at all universe
levels. The argument implements the two reductions in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.6.9,
pp. 716–719: the passage from the local limits (4)–(5) to the limit of the
sum (6), and the vanishing of (6) after grouping the lifts by represented
cosets. The notation is that of the statement page `ArchimedeanDescent.md`.
The proof uses four private lemmas in the namespace `ArchimedeanExpansion`.

**Corrected local limits** (`localLimit`). Fix a lift $x$, a splitting
index $l$ and a place $v$. By continuity at zero, composed with
$1/n\to 0$, the phase $p_{x,v}(1/n)$ tends to $p_{x,v}(0)=1$. Multiply this
limit by the assumed limit of $\sum_{r_v} b_{x,l,v}(n,r_v)$ and distribute
the phase over the finite sum:

$$\sum_{r_v\in R_v} p_{x,v}(1/n)\,b_{x,l,v}(n,r_v)\longrightarrow S_{x,l,v}.$$

**Convergence** (`limit`). For each lift interchange the sums over the
families $r\in\prod_v R_v$ and over the splitting indices $l$. After the
factor $e_{x,l}$ is extracted, `Fintype.prod_sum` identifies the sum over
families of the translated products with the product over $v$ of the
corrected local sums above. Finite products and finite sums preserve limits
(`tendsto_finsetProd`, `tendsto_finsetSum`), so `approximant` tends to
`value`.

**One fibre** (`auxiliary_zero`). Fix a family $r$, a coset $t$ and an
index $n$ for which `RegularReduction` holds, and take its test space $T$,
linear form $\delta$, set of regular forms and vectors $\varphi_{x,l}$.
Write $\mathrm{label}_r(x)$ for `label r x`, the coset of $x$ modulo
`common r`. Form the vector

$$u=\sum_{x\,:\,\mathrm{label}_r(x)=t} i_x\sum_{l\in L_x} e_{x,l}\,\varphi_{x,l}\in T.$$

Linearity identifies $\nu(u)$, for every linear form $\nu$ on $T$, with
`auxiliary r t` evaluated on the array $(\nu(\varphi_{x,l}))_{x,l}$. Each
regular form therefore vanishes on $u$, and locality gives $\delta(u)=0$.
The realization on the fibre replaces $\delta(\varphi_{x,l})$ by the
translated product, so `auxiliary r t (translated r n)` is zero. This is
the use of the test functions (3) and of regular vanishing.

**Vanishing at one index** (`zero`). Suppose that `RegularReduction`
holds at $n$ for every family $r$ and every coset of the form
$\mathrm{label}_r(x)$. Distribute $i_x$ and interchange the sums over lifts
and families. For each family, `Finset.sum_fiberwise_of_maps_to` groups the
lifts by their labels in the finite image of the label map. Every label in
the image is $\mathrm{label}_r(x)$ for some lift $x$, so its fibre sum is
the auxiliary sum of the previous step and vanishes. Hence
`approximant n = 0`.

**Assembly** (`archimedeanDescent`). The first conclusion is `limit`. Under
the hypothesis of the second, the families and lifts are finite, so
`Filter.eventually_all` applied twice gives a common eventual range of $n$
on which the previous step applies; thus `approximant` is eventually zero.
It tends to `value`, and, being eventually equal to the zero sequence, also
to $0$. Uniqueness of limits in $\mathbb{C}$
(`tendsto_nhds_unique_of_eventuallyEq`) gives `value = 0`.
