# Proof of the twisted trace for one cycle of Levi factors

The theorem `Langlands.Endoscopy.Tempered.cycleExtension` proves
`Langlands.Endoscopy.Tempered.CycleExtensionStatement` in all its universes.
The computation follows `Langlands.BaseChange.cyclicExternalTensorTrace`, with
the last integrated operator replaced by its composite on the right with $T$.
No orbital integral or transfer is used.

Write $\sigma$ for `finRotate (m + 1)`, so $\sigma(i)=i+1$ for $i<m$ and
$\sigma(m)=0$. The hypothesis on $\eta$ says
$(\eta g)_i=g_{\sigma(i)}$ for $i<m$ and $(\eta g)_m=\theta(g_0)$. Let
$\pi=\rho^{\otimes(m+1)}$ be `FiniteTensor.external` of $m+1$ copies of $\rho$.

## The extension

Let $S$ be `PiTensorProduct.reindex` along $\sigma^{-1}$, so that
$S(x_0\otimes\cdots\otimes x_m)=x_{\sigma(0)}\otimes\cdots\otimes x_{\sigma(m)}$.
Let $E_i=T$ for $i=m$ and $E_i=\mathrm{id}_V$ otherwise. The linear
equivalence $e=(\bigotimes_i E_i)\circ S$ (`PiTensorProduct.congr` after the
reindexing) sends $\bigotimes_i x_i$ to $\bigotimes_i E_i\,x_{\sigma(i)}$, which is
the formula required for $A$.

It intertwines $\pi$ with $\pi\circ\eta$. Both $e\circ\pi(g)$ and
$\pi(\eta g)\circ e$ are linear, so it suffices to compare them on pure tensors
(`PiTensorProduct.ext`). The $i$-th factors are
$E_i\,\rho(g_{\sigma(i)})\,x_{\sigma(i)}$ and $\rho((\eta g)_i)\,E_i\,x_{\sigma(i)}$.
For $i<m$ both equal $\rho(g_{\sigma(i)})x_{\sigma(i)}$. For $i=m$ they are
$T\rho(g_0)x_0$ and $\rho(\theta(g_0))Tx_0$, which agree because $T$ is an
equivalence from $\rho$ to $\rho\circ\theta$. Then $A$ is
`Representation.Equiv.mk e _`.

## Fixed product functionals

Let $\Omega(\bigotimes_i x_i)=\prod_i\omega(x_i)$ with $\omega\circ T=\omega$.
On a pure tensor,
$$
\Omega\Bigl(A\bigotimes_i x_i\Bigr)=\prod_i\omega(E_i x_{\sigma(i)})
=\prod_i\omega(x_{\sigma(i)})=\prod_i\omega(x_i),
$$
where the second step uses $\omega\circ T=\omega$ at $i=m$ and the last
reindexes the product along the bijection $\sigma$ (`Equiv.prod_comp`). Two
linear functionals on the tensor product that agree on pure tensors are equal.

## The trace on a product test

Let $t_i=\rho(\psi_i)$ be the integrated action of the single-factor test
$\psi_i$. By `Hecke.exists_common_finiteDimensional_fixedVectors` there is an
open compact subgroup $K$ whose space of fixed vectors $W=V^K$ is
finite-dimensional and contains the range of every $t_i$. Put
$t'_i=t_iE_i$, so $t'_m=t_mT$ and $t'_i=t_i$ for $i<m$. Each $t'_i$ has range
in $W$. Let $f_i\colon V\to W$ be $t'_i$ with its codomain restricted to $W$,
let $g\colon W\to V$ be the inclusion and put $q_i=f_i\circ g\in\operatorname{End}(W)$.

*Single factor.* By `convolutionProduct_succ` and
`Hecke.integratedAction_convolution`, induction on $m$ gives
$\rho(\psi_0*\cdots*\psi_m)=t_0t_1\cdots t_m$, the order of
`BaseChange.convolutionProduct`. Only the last factor of $t'_0\cdots t'_m$
differs from $t_0\cdots t_m$, and it is $t_mT$; splitting off the last factor
of the list (`List.ofFn_succ'`) gives
$$
\rho(\psi_0*\cdots*\psi_m)\,T=t'_0t'_1\cdots t'_m .
$$
This also holds for $m=0$, where it reads $\rho(\psi_0)T=t_0T$. The range of
the product lies in the range of $t'_0$, hence in $W$. By
`FiniteRankEnd.trace_eq_subspace` its finite-rank trace is the trace of its
restriction to $W$. Induction on the list gives
$t'_0\cdots t'_m\circ g=g\circ q_0\cdots q_m$, so that restriction is
$q_0\cdots q_m$, and
$$
\operatorname{tr}\bigl(\rho(\psi_0*\cdots*\psi_m)T\bigr)
=\operatorname{tr}_W(q_0q_1\cdots q_m).
$$

*Cycle.* For the product measure, `integratedAction_external_tprod` shows that
the integrated action of $\psi_0\otimes\cdots\otimes\psi_m$ on
$\rho^{\otimes(m+1)}$ is $\bigotimes_i t_i$. Composing with
$A=(\bigotimes_iE_i)\circ S$ and using `PiTensorProduct.map_comp` twice,
$$
\Bigl(\bigotimes_i t_i\Bigr)A=\Bigl(\bigotimes_i t'_i\Bigr)S
=\Bigl(\bigotimes_i g\Bigr)\circ\Bigl(\bigotimes_i f_i\Bigr)\circ S .
$$
This is the finite-rank endomorphism `FiniteRankEnd.ofFactorization` of
$(\bigotimes_i f_i)\circ S$ and $\bigotimes_i g$, and
`FiniteRankEnd.trace_factorized_cyclicTensor` evaluates its trace as
$\operatorname{tr}_W(q_0q_1\cdots q_m)$. The two traces agree, which is the
third conjunct.

## Matched cycle tests

Let $P$ be the set of pairs $(\psi_0\otimes\cdots\otimes\psi_m,z)$ with
$z$ matched to $\psi_0*\cdots*\psi_m$, so that `CycleMatch` is membership in
the complex span of $P$.

*Totality.* Since every single-factor test has a match, the first projections
of the elements of $P$ are exactly the pure product tests. The first projection
is linear, so it maps the span of $P$ onto the span of the pure product tests
(`Submodule.map_span`), which is the whole test space by
`SchwartzBruhat.span_piTensor`. Hence every test $F$ is the first coordinate of
some $p$ in the span of $P$, and $F$ is matched to the second coordinate of $p$.

*Values.* The map $p\mapsto\Theta_A(p_1)-p_2$, where $\Theta_A$ is the twisted
distribution of $A$, is linear. It vanishes on $P$: for
$p=(\psi_0\otimes\cdots\otimes\psi_m,z)$, the previous section gives
$\Theta_A(p_1)=\operatorname{tr}(\rho(\psi_0*\cdots*\psi_m)T)$, and this equals
$z$ by the hypothesis on matched values. So it vanishes on the span of $P$,
which is the last conjunct.
