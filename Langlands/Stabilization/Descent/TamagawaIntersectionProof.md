# Counting components by differences of logarithms

`Langlands.Stabilization.Descent.tamagawaIntersection` proves
`TamagawaIntersectionStatement`. In the calculation of Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, pp. 100–101, the kernel on coinvariants
is related to components through duality. Here the exponential diagram gives
a direct calculation for the index of Mœglin–Waldspurger, vol. 2, VII.7.14,
p. 914.

For a subgroup $H$ of $S$, suppose $p(\ker\delta)\subseteq H$ and
$\delta(p^{-1}H)\subseteq\ker p$. The map from $p^{-1}H$ to the discrete
group $\ker p$ given by $\delta$ is continuous. Its kernel is open in
$p^{-1}H$. As $p$ restricts to an open map onto $H$, the subgroup
$p(\ker\delta)$ is open and thus closed in $H$. It is connected as the
image of a real vector space. This proves $H^0=p(\ker\delta)$ in
`neutral_exp`. Applying the relative index formula for images first to $p$
and then to $\delta$ gives

$$
[H:H^0]=[\delta(p^{-1}H):\delta(\ker p)].
$$

Apply the same description of the identity component to $q$ and $\ker E$.
A logarithm $y$ exponentiates into $(\ker E)^0$ precisely when subtracting
a period from $y$ puts it in $\ker\varepsilon$. Thus
$\varepsilon y\in\varepsilon(\ker q)$. For $y=Lx$, this is the condition
$L\delta x\in\varepsilon(\ker q)$. Injectivity of $\sigma$ forces $\delta x$
to be a period $u(a)$. By compatibility of the period embeddings and the
image hypothesis, the remaining condition is that $a$ maps to zero modulo
$\operatorname{im}(R.v)^*$, exactly $a\in K=\ker f$. Consequently

$$
p^{-1}Z=\delta^{-1}(u(K)),\qquad \delta(\ker p)=u(dA).
$$

The same compatibility implies $f\theta=f$. The lattice theorem
`tamagawaTwist`, the proof of `TamagawaTwistStatement` in the module
`Langlands.Stabilization.Descent.TamagawaTwistProof`, then applies to $f$
on $A$. Its determinant identities and the positivity of `splitDet`
give $n=[K:dA]>0$. For every $a\in K$, $na\in dA$.
Dividing its lifted logarithm by $n$ in the real vector space shows
$u(a)\in\delta(U)$. Hence $\delta(p^{-1}Z)=u(K)$, and `period_count`
computes $[Z:Z^0]=n$. Substituting this order in the determinant formula of
`tamagawaTwist` proves the relative-index assertion.
