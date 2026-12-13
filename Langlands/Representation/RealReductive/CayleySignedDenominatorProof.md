# Signed Weyl denominators across a semiregular Cayley transform

`cayleySignedDenominator` proves `CayleySignedDenominatorStatement`. Let $s$ be the common projection of the two cover points. In the ambient Lie algebra the two exponents have the form

$$K(Y)+tT,\qquad K(Y)+tV,\qquad K(Y)=Y-\operatorname{Im}\alpha(Y)T.$$

Indeed, the hypotheses on $\kappa$ and $V'$ give the second formula after inclusion. Since $\alpha$ is imaginary and $\operatorname{Im}\alpha(T)=1$, we have $\alpha(K(Y))=0$. Hence $K(Y)$ commutes with $U$. The root plane relations give $[U,T]=V$ and $[U,V]=T$.

## Continuous quotients

On the first Cartan, $\alpha$ evaluates to $t\alpha(T)$ on the exponent, with $\alpha(T)\ne0$. On the second Cartan, `exists_cayley_split_root` constructs a real root $\beta$ evaluating to $t$ and having character value one at $s$. It also shows that $s$ fixes $U$.

Apply `exists_signed_axial_factor` to these roots. The signed denominators at the translated cover points are $tF(Y,t)$ and $|t|F'(Y,t)$ for continuous complex functions $F,F'$. The absolute value comes from the signed real-root factor. The assumption excluding all other walls on the first Cartan gives $F(0)\ne0$.

## A common square and the choice of sign

By `exists_cayley_discriminant`, the two ordinary discriminants are restrictions of a single smooth real function $W(Y,q)$ to $q=t^2$ and $q=-t^2$. The proof uses conjugation along $U$ followed by analytic continuation in $t$. Projecting the cover exponentials to the group and applying `signedDenominator_sq` gives

$$
(tF)^2=(-1)^{|P|} W(Y,t^2),\qquad
(|t|F')^2=(-1)^{|P'|} W(Y,-t^2).
$$

Now `exists_common_quadratic_factor` divides $W(Y,q)$ smoothly by $q$, obtaining $B(Y,q)$. Continuity of the first quotient and $F(0)\ne0$ force $B(0)\ne0$. The second square identity then implies $F'(0)\ne0$, so no separate use of imaginary regularity on the second Cartan is needed.

Take a smooth compactly supported function $d$ agreeing with the positive square root of $B/B(0)$ near zero. The normalized quotients $F/F(0)$ and $F'/F'(0)$ have the same squares as $d$ on their respective axes away from $t=0$. All three functions tend to one at the origin, excluding the opposite sign nearby. Thus $D=F(0)d$ and $b=F'(0)/F(0)$ give the two required formulas. For small nonzero $t$ both products are nonzero, which gives regularity by `mem_rhoCoverRegularSet_of_signedDenominator_ne_zero`.
