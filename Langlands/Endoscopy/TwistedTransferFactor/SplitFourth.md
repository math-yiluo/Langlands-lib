# The fourth factor at a split exchange

`SplitFourthStatement` identifies the KS source determinant for a matched regular point of an exchanged pair with the ordinary moving determinant of its ordered norm. Over a nonarchimedean local field, the KS fourth factor is the ordinary discriminant quotient at the norm, with the same auxiliary target. The power of two from the full moving determinant cancels exactly.

Let $F$ have characteristic zero. Take affine group schemes $G,H,K$ locally of finite type over $F$, with the same hypotheses on $G\times H$, and an isomorphism $\tau:H\simeq G$. Use the [exchange](SplitExchange.md) $\alpha(x,y)=(\tau(y),\tau^{-1}(x))$. Take norm data $N$ for $\alpha$ and an automorphism $\theta$ of $K$, together with an auxiliary extension $E$ with automorphism $\varphi$ of $J$. For regular representatives $\delta$ on $J$ and $p$ on $G\times H$, require `N.Related` between $E(\delta)$ and $p$. Here $E(\delta)$ denotes projection. The ordered norm $q=p_1\tau(p_2)$ belongs to $G(F)$ and is defined independently of the target chart.

Put $b=d\operatorname{Int}(q)$ and $r=\dim_F\ker(1-b)$. Then

$$
N.\mathrm{det}=2^r,\qquad
\mathrm{ksDet}(N,p)=\det\big(1-b\mid\mathfrak g/\ker(1-b)\big).
$$

Taking residue-normalized absolute values and square roots in the numerator of [the KS fourth factor](Fourth.md) gives

$$
\mathrm{ksFourth}(N,E,\delta,p)=
\frac{\mathrm{sqrtDiscriminant}(1,q)}{\mathrm{sqrtDiscriminant}(\theta,E(\delta))}.
$$

For any regular representative of $q$ on the ordinary source the right hand side is `Transfer.deltaIV` with that representative. The determinant formula and the displayed quotient require no additional regularity hypothesis on $q$. This calculation concerns the fourth factor alone and does not identify the target matching relation with ordinary matching.

## Origin

The [full moving determinant](SplitDiscriminant.md) retains $2^r$. In the [ambient torus calculation](ExchangeChart.md), the first projection with trivial second coordinate gives a complementary projection even after extension to the algebraic closure. The chart exponent equals $r$ because fixed dimension is invariant under scalar extension and geometric twisted conjugacy. The chart determinant descends by the defining equality of the norm data. Thus removing the moving torus directions as in KS §4.5 cancels this entire scalar, including at residue characteristic two.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the fourth factor.
