# Independence of conjugate self-duality and parity from the lift

`parityChangeLift` proves `ParityChangeLiftStatement` from the [definitions of duality and parity](ConjugateDuality.md). For any group $\Gamma$, representation $\rho:\Gamma\to\mathrm{GL}_N(\mathbb C)$ and $a\in\Gamma$, replacing the lift $w$ by $wa$ changes the [conjugation data](ParityComparisonStatement.md) by
$$
 c'(g)=a^{-1}c(g)a,\qquad d'=d\,c(a)a.
$$
Both directions of the result follow from transport to these new data. Indeed, `changeLift_cancel` checks that translating again by $a^{-1}$ restores $c$ and that the square becomes
$$
 d'c'(a^{-1})a^{-1}=d\,c(a)a\,a^{-1}c(a)^{-1}a\,a^{-1}=d.
$$

## Unsigned duality

Let $A$ be the invertible intertwiner for $c$. The identity $a c'(g)=c(g)a$ applied to $g^{-1}$ gives $c(g)^{-1}a=a c'(g)^{-1}$. Hence $A'=\rho(a)^t A$ is invertible and satisfies
$$
 A'\rho(g)=\rho(a)^t(\rho(c(g))^{-1})^t A
 = (\rho(c'(g))^{-1})^t A'.
$$
This proves `duality_changeLift` directly by reversing the order of factors under transpose.

## Transport of a pairing of sign $\varepsilon$

Given a witnessing form $B$, `parity_changeLift` uses $B'(x,y)=B(\rho(a)x,y)$. Injectivity of $\rho(a)$ gives left nondegeneracy and surjectivity gives right nondegeneracy. Since $a c'(g)=c(g)a$, invariance of $B$ gives
$$
 B'(\rho(c'(g))x,\rho(g)y)=B(\rho(c(g))\rho(a)x,\rho(g)y)=B'(x,y).
$$

To track the square, set $b=d\,c(a)d^{-1}$. The relations $c(d)=d$ and $c^2(a)=d^{-1}ad$ give $c(b)=a$, and $bda=d'$. Apply the symmetry of $B$ and then its invariance at $b$ to get
$$
 \begin{aligned}
 B'(x,y)&=\varepsilon B(y,\rho(da)x)\\
 &=\varepsilon B(\rho(c(b))y,\rho(bda)x)\\
 &=\varepsilon B'(y,\rho(d')x).
 \end{aligned}
$$
The sign condition $\varepsilon\in\{1,-1\}$ is carried along unchanged. This argument works separately for each witness, so the equivalence holds for every complex $\varepsilon$ without a uniqueness assumption on the parity.
