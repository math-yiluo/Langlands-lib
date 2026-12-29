# The trace of a normalized induced model

`ParabolicChart.inductionTrace` proves `InductionTraceStatement`. The proof uses
the compact model calculation of `Langlands.BaseChange.TwistedVanDijk.Proof`
with the Iwasawa and normalization conventions of `ParabolicIntegral`. The
argument applies to a full smooth induced model with an involutive twist. The
compact subgroup need not be stable under this twist. Write $r$ for
`P.root`, the positive square root of the modulus in the chart, assumed
multiplicative. Let $\sigma$ act on $V$ with endomorphism $A$, and let
$\pi$ act on sections with endomorphism $T$, so $(Tw)(\theta(g))=A(w(g))$.

## The kernel

Take a compact open subgroup $J_0$ for which $f$ is bi-invariant, using
`Hecke.TestFunction.commonCompactOpenBiInvariance`. In `traceLevel_nonempty`
the intersection $J=J_0\cap\theta^{-1}(J_0)$ gives a level at which $f$ is
also right invariant by $\theta(J)$. For $g,k$ in the ambient group,
`traceKernel` defines the following test on the Levi.

$$
b_{g,k}(m)=r(m)\int_U f(g^{-1}i(m)\theta(u)\theta(k))\,du.
$$

The chart's closed product embedding gives a compact bound for the support in
$(m,u)$. A sufficiently small variation of $m$ multiplies the argument of $f$
on the left by an element of $J$, uniformly in $u$. Together with smoothness
of $r$, this proves local constancy. The kernel is separately right invariant
by $J$ in $g$ and $k$. Replacing $g$ by $i(a)u_0g$ replaces the test by
$r(a)$ times its left translate by $a$. In the integral this uses a left
translation of $u$ by the inverse image of $u_0^{-1}$ under the chart action
at $a^{-1}m$.

## Evaluation and trace

Equivariance and $j=i$ give $i(\tau(m))=\theta(i(m))$, so injectivity of
$i$ makes $\tau$ involutive as well. Both automorphisms are continuous by
the chart hypotheses. Each preserves Haar measure because its positive Haar
character has square one. In `traceIwasawa`, applying $\theta$ to the
Iwasawa formula and changing the Levi variable by $\tau$ gives the coordinates
$i(m)\theta(u)\theta(k)$ with
measure $dm\,du\,dk$. After left translation by $g^{-1}$, the formula for
the integrated action paired with any linear functional on the inducing
space reduces by covariance and the twist law to the kernel above. Compact
support of the test times the smooth coefficient gives integrability, and the
closed embedding supplies integrability on every fixed $k$ slice.

For a $J$-fixed vector $w$, evaluation at $g$ of $\pi(f)Tw$ is consequently

$$
\sum_x c\,\sigma(b_{g,k_x})A(w(k_x)),
$$

where $k_x$ represents $x\in K/(K\cap J)$ and $c$ is the measure of $K\cap J$
in $K$. The covariance and right invariance of the kernel give a $J$-fixed
section even for arbitrary tuples in place of $w(k_x)$. Fullness and
injectivity of evaluation yield the linear map from tuples to sections.

Let $Z$ be the $J$-fixed space, finite-dimensional by admissibility of
$\pi$. Left invariance of $f$ puts the range of $\pi(f)T$ in $Z$. Write
$R$ for evaluation on representatives and $S$ for the section map of
`traceSection_lift`. The restriction of $\pi(f)T$ to $Z$ is $SR$ by
`eval_traceSection`. The finite-rank trace identity
`FiniteRankEnd.trace_ofFactorization` replaces its trace by that of $RS$ on
the tuple space, even when $V$ is infinite-dimensional. Each block
$c\,\sigma(b_{k_x,k_y})A$ has finite rank by admissibility of $\sigma$.

`FiniteRankEnd.trace_blockOperator` sums the diagonal traces. Fubini and
the coset decomposition give $\sum_x c\, b_{k_x,k_x}=\varphi$ in
`traceKernel_diag`, where $\varphi$ is the specified normalized constant
term. Linearity of the integrated action gives
$\operatorname{tr}(\pi(f)T)=\operatorname{tr}(\sigma(\varphi)A)$.
