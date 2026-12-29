# Centralizer descent for one lattice class

`centralizerReduction` proves `CentralizerReductionStatement` for a fixed
lattice $J$ and stable distribution $\delta$. This is the tensor calculation
in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.3.8, printed p. 294, and III.7.1(2)–(15),
printed pp. 393–399. The sum here is `rhoEndoscopicJ`. The quasi-split inner
identity convention of II.3.8 uses the separate map `rhoIdentityJ`.

## The summation set and the auxiliary factors

With compatible Haar measures fixed, `transferTerm` pulls back the logarithmic
germ and transfers the stable induction quotient to the ordinary one. Both
germ spaces use a common $N$ for root numerators. In applications $N$ is a
positive denominator. The proof imposes no condition on $N$.
`slots_sum` evaluates the linear maps
of (3) at $\delta$ and uses `Fintype.sum_sigma` to index the result by pairs
$s=(\tilde s,J')$ with $J'\mapsto J$. Every such pair has an image
$\bar s$ under `C.project`. Thus `IsEmpty C.B` rules out every summand and
gives the vanishing in (12) without either comparison hypothesis. The
geometric criteria for emptiness lie outside this argument.

Write $j\in\dot Y_M$, $a_j=c_M[j]$, and $0$ for `C.base`. In the
normalization of (8), $d(\tilde s,j)=\Delta'_{s,j}/\Delta_j$ and
$d_s=d(\tilde s)$ satisfies $d_s\Delta'_{s,0}=\Delta_0$. To prove (9),
`cancel` clears the nonzero denominator $\Delta_j$ and cancels the nonzero
base value $\Delta_0$ in

$$
d_s\Delta'_{s,j}\Delta_0
 =d_s\Delta'_{s,0}\Delta_j=\Delta_j\Delta_0.
$$

The first equality uses `C.conjugacy` and the second uses `C.normalize`
and commutativity. Thus $d_s(\Delta'_{s,j}/\Delta_j)=1$.

## From one summand to the barred sum

`term` uses `C.index` to identify the elliptic center-index ratio
`matrixEndoscopicFactor` with $i_s$. By `C.stable` and `C.descent`,
(5)–(6) contribute the stable descent factor $e_s d_s$ and the transfer
weight $a_j\Delta'_{s,j}/\Delta_j$. The `Nonstandard` hypothesis for $s$
implements (2) after the cover maps. It replaces `C.compare s (C.τ s)`
by $c_s^{-1}\sigma_{\bar s}$, where $c_s$ is the comparison kernel order.
By linearity and (9) the summand becomes

$$
\sum_j a_j P_j\bigl(i_s e_s c_s^{-1}\sigma_{\bar s}\bigr),
\qquad P_j=\texttt{C.push}\ j.
$$

For (10)–(14), `regroup` applies the vector identity of `centralizerIndex`.
The two paths in the center diagram and the fibre equivalences give
$i_s e_s c_s^{-1}=\bar i_{\bar s}/m$
where $m$ is the cardinality of the fibre over $\bar s$. Each fibre is
nonempty by surjectivity, so its total weight is $\bar i_{\bar s}$.
Exchanging the finite sums and using linearity of $P_j$ now gives

$$
\rho^{\tilde G,\mathcal E}_J(\mathbf M',\delta)
 =\sum_j a_j P_j\left(\sum_{\bar s}\bar i_{\bar s}\sigma_{\bar s}\right).
$$

## Ordinary comparison

`Ordinary` supplies the centralizer comparison on p. 399 for each $j$.
It identifies `C.push j C.barred` with the ordinary coefficient on
`C.component j`, including ordinary vanishing when the barred sum is empty.
`compare_rho` expands the distribution transfer `C.transfer` inside the
linear basis extension `rationalRhoJ` and applies these identities term by
term. This gives (15) with $\tau=\operatorname{transfert}(\delta)$.
