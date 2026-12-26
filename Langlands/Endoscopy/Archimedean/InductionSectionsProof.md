# Comparing Hilbert norms by compact averaging

`inductionSections` proves `InductionSectionsStatement`. This is a norm
comparison for the transport of induced sections in Waldspurger, *La formule
des traces locale tordue*, §2.8, p. 41, as used in Mœglin–Waldspurger,
IV.1.2, p. 429.

Equality in the Hilbert space gives equality of continuous restrictions on
$K$ by full support of Haar measure. Right covariance and $G=KP$ give
equality on $G$. The embedding contains the dense image of smooth sections.
The extension of the restriction of $F$ to $K$ equals $F$ by the same
factorization, so the action on compact picture vectors gives left
translation. Taking the real part of the $L^2$ inner product gives
$N_P(F)^2=\int_K\|F(k)\|^2\,dk$, where $N_P$ denotes the norm after
embedding.

For unitary inducing data and imaginary exponents, `integral_left` uses
unitarity of normalized induction to keep this integral unchanged under
left translation. For $g=bs$ with $b\in K$ and $s\in P$, `integral_right`
gives
$$
\int_K\|F(kg)\|^2\,dk=w_P(g)N_P(F)^2.
$$
Here $w_P(g)$ is the squared norm multiplier of the inducing action of
$s^{-1}$. The formula follows by covariance and right invariance on $K$.

Suppose $\|D(\theta x)\|=\|F(x)\|$. Average
$\|D(\theta(l)k)\|^2$ over $K\times K$ with probability Haar measure.
Integration first in $k$ gives $N_Q(D)^2$. The integrand is continuous on
a compact space, so Fubini applies. Integration first in $l$ gives
$w_P(\theta^{-1}k)N_P(F)^2$. Pulling the constant out of the integral
gives the squared norm ratio. Lean's Bochner integral convention allows
this last identity even without a measurability lemma for the chosen
factorization. If the integral of the weight is positive, take its square
root. Otherwise every matching $D$ has zero norm, and applying the same
identity to $\theta^{-1}$ shows the same for $F$. In that case the
positive factor $1$ works.
