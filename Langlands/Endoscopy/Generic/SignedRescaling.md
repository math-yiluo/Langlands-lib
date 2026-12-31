# Prescribing the centralizer mass in a signed chart

The cancellation in Varma, *On descent and the generic packet conjecture*,
Lemma 6.7, p. 146 motivates this internal normalization lemma. It separates
a change of measures from the evaluation of the transfer factor.

For a twisted transfer datum $D$ on $G$, `rescaleTwisted D a` multiplies
both the centralizer measure at $y$ and every factor $D(\gamma,y)$ by
$a(y)\in\mathbb R_{\ge0}$. It multiplies the left quotient measure by
$a(y)^{-1}$, keeping the representatives and their indices fixed.

`SignedRescalingStatement` uses the setting of `SignedCentralizerMassStatement`.
Here $G=\mathrm{GL}_n(E)$ with the signed inverse transpose involution
$\theta$ over a finite extension of a characteristic-zero nonarchimedean
local field $F$. The group $H$ maps onto the fixed group by $\iota$.
The exponential chart $e$ at zero uses an equivariant linear embedding $i$
of the Lie space into matrices, commutators $d_x$ and the nondegenerate
trace pairing with field trace. Fix a normalized datum $D$, an ambient
measure and $c>0$. There exists a strictly positive function $a$ such that
the new datum $D'$ is normalized for the same measure and gives exactly
the same matching relation for every family of stable orbital functionals.

Consider any expression $p^{-1}y\theta(p)=\iota(e(tx))$ with $t\in F^\times$,
$tx$ in the chart source and $i(x)$ of separable characteristic polynomial.
Suppose the original centralizer measure at $y$ has positive coefficient
$m$ in the comparison with self-dual volume on $\ker d_x$ at $p$. Then
$a(y)m=c$ and the new measure has exactly the coefficient $c$ there. For
any real $\tau$ and complex $R$,
$$
 D'(\gamma,y)=\tau c R \quad\Longleftrightarrow\quad D(\gamma,y)=\tau m R.
$$
The choice of $a(y)$ is independent of $p,t,x$ and $\gamma$. This uses
uniqueness of the coefficient after absorbing $t$ into $x$. Existence of
the initial local volume comparison and the original factor evaluation
are separate inputs.
