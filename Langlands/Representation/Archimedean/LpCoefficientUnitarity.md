# Unitarity from a model by Lᵖ coefficients

`HarishChandraPair.RightCoefficientModel` describes a complex-linear map $T$ into measurable complex functions on a group $G$. For each $k$ the action of $\rho(k)$ becomes a right translate under $T$. For each $X$ in the real form, a measurable curve through the identity realizes $D=\pi(X)$ by differentiation of right translates, at every parameter value and for all vectors. This definition abstracts the identities for matrix coefficients with fixed left functional.

Equip $G$ with an s-finite right-invariant measure and assume $T x\in L^p$ for all $x$ and $p>2$. Suppose there is a nonzero vector with positive $L^p$ norm of its image for every such $p$, and that for each $x\ne0$ and each $y$ one has $\|Ty\|_p\le C(x,y)\|Tx\|_p$ uniformly in $p$. Then `RightCoefficientModel.isUnitarizable` produces an invariant positive form with skew real infinitesimal action in the sense of `HarishChandraPair.IsUnitarizable`.

The proof uses `nonempty_lpLimitNorm` and `InnerProductSpace.ofNorm` to put an inner product on the original vector space. Right translation preserves the limiting norm, so complex polarization gives invariance under $\rho$. By `LpLimitNorm.add_smul_le_of_rightDeriv` the norm satisfies
$$\|x+t D x\|\le \|x\|+t^2\|D^2 x\|$$
for real $t$. Here the derivative condition applied to $D^2x$ gives continuity of the second derivative. Cauchy–Schwarz bounds the real part of $\langle x,x+t D x\rangle$ by $\|x\|$ times the right hand side. Consequently $t^2\|x\|\|D^2x\|-t\operatorname{Re}\langle x,Dx\rangle$ attains a minimum at zero. Its derivative there vanishes. Applying the resulting diagonal identity to sums and then replacing the second argument by its multiple by $i$ gives both components of the skew identity.
