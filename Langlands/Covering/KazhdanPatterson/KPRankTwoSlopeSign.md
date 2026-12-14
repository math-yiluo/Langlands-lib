# Quadratic signs at nonsplit singular powers

Let $F$ be a characteristic-zero nonarchimedean local field containing a primitive $n$-th root of unity for $n>0$ even. Write $B_n(a,d)$ for [the slope](KPRankTwoAffineTransfer.md) of the matrix power. Suppose $d_0$ is a nonsquare and $B_n(a_0,d_0)=0$. Then $a_0=0$ and the product

$$
  (d-a^2,2a)_{2,F}\,(d_0,B_n(a,d))_{2,F}
$$

is constant near $(a_0,d_0)$ on the set where $B_n(a,d)\ne0$. Both symbols use `kpQuadraticEntrySign`. This is `KPRankTwoSlopeSignStatement`, proved by `kpRankTwoSlopeSign`.

## Proof

For $b^2=d_0$ in an algebraic closure, the first row of the power gives $(a_0+b)^n$ by evaluation on the column $(1,b)$. The same holds for $-b$, so the eigenvalue ratio is an $n$-th root of unity in $F$. If the ratio differs from $-1$, solving for $b$ puts it in $F$, a contradiction. Thus $a_0=0$.

Write $n=2m$. Multiplication by the square of the matrix gives a continuous coefficient $C_m$ with $B_n=2aC_m$. At $(0,d_0)$ the square is scalar and induction gives $C_m=m d_0^{m-1}\ne0$. Nearby, $d-a^2$ differs from $d_0$ by a square factor. Multiplying the symbols removes the factor $(2a)^2$ from their second argument and leaves $(d_0,C_m)_{2,F}$, locally constant by `kpQuadraticEntrySign_eventually`.

This internal consequence of the companion power calculation and [quadratic symbol stability](KPStarFactorStability.md) isolates the sign cancellation needed to change orbit coordinates by the slope in rank-two orbital transfer.
