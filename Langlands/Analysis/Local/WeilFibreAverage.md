# Interchanging a quotient average and a kernel integral

Let $p:T\to Y$ be surjective with a Weil projection for $S\subseteq T$.
Let $R\subseteq J$ have a compatible quotient measure on $R\backslash J$.
Suppose both subgroups are closed and $e:S\to R$ preserves their Haar
measures. `IsBalancedAverage` describes a measurable nonnegative function
$F(t,j)$ satisfying $F(ts,j)=F(t,e(s)j)$ and two functions $u,v$ with

$$u(Rj)=\int_T F(t,j)\,dt,\qquad v(p(t))=\int_J F(t,j)\,dj.$$

`IsBalancedAverage.lintegral_eq` proves that the integral of $u$ on
$R\backslash J$ equals the integral of $v$ on $Y$. Choose a normalizing
density $\rho$ on $J$ with integral one along every $Rj$. Lift the integral
of $u$ to $J$ using this density, then interchange the $J$ and $T$ integrals.
Apply the right kernel formula on $T$ to the integral of $F(t,j)\rho(j)$
over $J$. In its inner integral over $S$, the translation identity and
measure transport give exactly the $R$-average of $F(t,\cdot)$.
`IsCompatible.lintegral_average_mul_normalizer` then removes the density
and the average together, giving $v(p(t))$. Tonelli's theorem allows infinite
values throughout.

This is a measure-theoretic consequence of Weil integration. Its application
to the multiplier charts for the similitude group products of Kottwitz
(1986, §4, pp. 249–250) and Clozel (1990, §6.1, pp. 282–285) uses
$F(t,j)=f(tgj)$ and $e(s)=g^{-1}sg$ at a fixed representative $g$.
