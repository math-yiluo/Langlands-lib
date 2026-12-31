# Unitary regularity of the weight under rank-one clearing

`clearingReduction` proves `ClearingReductionStatement`. Assume `ChamberClearingStatement` and take standard pairs with `RegularData` on the open regular set $S$. The proof gives a single Laurent denominator nonvanishing throughout the unitary torus for the weighted operator on $S$. The finite decomposition and the clearing of the underlying standard operators enter as hypotheses.

## One part of the fixed space

Fix a part $T$ in the decomposition of the identity. In chamber $P$ write $s$ for the initial parameter, $y=s+\mathrm{shift}(l)$ and $z=s+\mathrm{shift}(l/2)$. The standard pair identities let us evaluate the operators at $y$ and $z$ with auxiliary variable zero. Multiply the chamber operator on the right by $T$ and on the scalar side by

$$
 \frac{r_P(z)^2}{r_P(s)r_P(y)}.
$$

This defines `adjusted`. When all three parameters belong to $S$, the calculation `HalfShift.cancel` identifies the result with $m_P(z)V_P(s)U_P(y)$. Indeed in the notation of `HalfShiftClearing` the mixed product is $J'_P(s)J_P(y)T$, the returns are $B_P(s)$ and $B_P(z)$, and $a,b,c$ are $r_P(s)^2,r_P(s)r_P(y),r_P(z)^2$. The two returns are invertible by `RegularData`.

At fixed $s\in S$ the scalar multiplier near $l=0$ is a product of the half corrections by `HalfShift.factors_half`. For any continuous complex linear functional $L$ on endomorphisms, test the original chamber with $A\mapsto L(AT)$. By `regularWeight` the original smooth family has weighted limit $W(s)$, and `HalfShift.corrected` preserves the tested limit. Thus the scalar family obtained by applying $L$ to `adjusted` has weighted limit $L(W(s)T)$.

## One Laurent presentation

Choose a direction $\xi$ with every $\theta_P(\xi)$ nonzero, using density of the regular directions. On the ray $l=t\xi$ both displaced parameters lie in $S$ for small $t$ at each $s\in S$. Their phase multipliers are exponentials of linear functions of $t$. Consequently the three pole-free fractions giving $m_P(z)V_P(s)U_P(y)$ yield a `RayFraction` by translation, composition and scalar multiplication. The sum over chambers with coefficients $\theta_P(\xi)^{-1}$ is again a `RayFraction`.

Let $k$ be the dimension of the relative space. By `HasWeight.ray_tendsto`, applying $L$ to this sum and multiplying by $t^{-k}$ gives limit $L(W(s)T)$ through nonzero real $t$. The coefficient argument of `RayLaurent` therefore gives `PoleFreeOn` for $s\mapsto W(s)T$. Finally sum the finitely many parts, using $\sum_i T_i=1$. The resulting denominator works at every point required by `UnitaryWeightStatement`.
