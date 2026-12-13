# Cartan length and the elliptic discriminant

`RealReductiveGroup.exists_elliptic_length_le` compares the Cartan length
$\sigma$ of a conjugator $x\in{}^0G$ with the length of $x^{-1}tx$ for
$t$ in an elliptic Cartan subgroup. The proof takes $q=1$ in

$$
 |D(t)|^q(1+\sigma(x))\le C(1+\sigma(x^{-1}tx)),
$$

where $D$ is `weylDiscriminant` and $C>0$ is independent of $x,t$.
This is the length estimate needed for the truncation in Wallach,
*Real Reductive Groups I* (1988), §7.4.3, printed pp. 244–245.
Wallach uses a logarithmic operator norm and a lower bound involving the
smallest absolute eigenvalue of the polar displacement operator. The
following trace argument gives a determinant bound sufficient for a
polynomial loss.

## Growth in a polar direction

Write $\beta$ for the positive involution trace form and identify group
elements with their images in the ambient algebra. For a self-adjoint $X$
put $C_s(a)=\exp(sX)a\exp(-sX)$ and $q_a(s)=\beta(C_s(a),C_s(a))$.
The derivatives from `PolarConjugationGrowth` give
$q_a''(s)=4q_{[X,a]}(s)$, since $X$ commutes with its exponentials.
Convexity for $d=[X,a]$ gives $q_d(s)+q_d(-s)\ge 2q_d(0)$.
Thus $q_a'(s)-q_a'(-s)-8q_d(0)s$ is nondecreasing on the positive
half-line and is zero at zero. A second mean value argument gives

$$
 q_a(1)+q_a(-1)\ge 2q_a(0)+4q_d(0).
$$

For $k$ in the maximal compact subgroup set $g=\exp(X)k\exp(-X)$.
The Cartan involution takes $g$ to $C_{-1}(k)$ and preserves the trace
size of the inverse in the sense that $\beta(\theta g,\theta g)=
\beta(g^{-1},g^{-1})$. Consequently the height
$H(g)=1+\beta(g,g)+\beta(g^{-1},g^{-1})$ dominates
$\beta(T_kX,T_kX)$ with $T_k=1-\operatorname{Ad}(k^{-1})$.
Indeed $k T_k X=-[X,k]$ and multiplication by $k$ preserves $\beta$.

## From one step to the whole ray

Work on $V=\mathfrak p\cap\operatorname{Lie}({}^0G)$. If $H(g)\le 2H(k)$,
compactness and the trace formula for $\sigma(\exp(T_kX))$ bound $T_kX$
in a fixed closed ball in $V$. In a fixed basis the adjugate of $T_k$
varies continuously with $k$. Applying it to that ball gives a compact
set containing $(\det T_k)X$. Homogeneity then bounds
$|\det T_k|\sigma(\exp X)$ by a constant, including for singular $T_k$.

`CompactCentralizerLengthProof` gives $\log H(g)\le B(1+\sigma(g))$.
Take $n=\lfloor B(1+\sigma(g))/\log 2\rfloor+1$ and $Y=X/n$.
If $H(\exp(Y)k\exp(-Y))>2H(k)$, `height_growth` applied to $\exp(-Y)$
gives $H(g)\ge 2^n$, contradicting the choice of $n$. Applying the
one-step estimate to $Y$ and multiplying by $n$ gives the desired linear
bound with the polar determinant.

Finally write $x^{-1}=u\exp X$ by polar decomposition. Since both $u$ and
$x$ belong to the zero group, $X\in V$. Compact factors and inversion
preserve Cartan length, so the bound applies to $x$ and $x^{-1}tx$.
By `weylDiscriminant_eq_ellipticCompactDenominator_mul`, the remaining
factor in $D(t)$ is the compact Weyl denominator. Both factors are
continuous on the compact Cartan subgroup, so their upper bounds absorb
the compact denominator and the additive constant in $1+\sigma(x)$.
