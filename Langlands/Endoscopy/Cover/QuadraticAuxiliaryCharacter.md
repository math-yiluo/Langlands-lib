# Genuine characters of the auxiliary pullback for elliptic SL₂

Let $F$ be a proper nontrivially normed field of characteristic zero,
$E=F[\sqrt d]$ with $d$ nonsquare and `hl : LocalClasses d`. Take the
pullback of `coverExtension hl` along $h(y)=y/\bar y$ on $E^\times$.
Use coordinates $(x,y)$ in this order, with $x$ on the root cover above
$h(y)$. The topology on the norm-one torus is the matrix topology.

This is a split calculation of the comparison character of Kaletha,
*Covers of reductive groups and functoriality*, §4.5, Proposition 4.5.1
and Remark 4.5.2, in the degree-two coroot model of `EndoscopicSL2`.
Write $e(x)$ for `liftSign hl x`. The map `auxiliaryGenuineEquiv` sends
a continuous character $\eta$ of $E^\times$ to the genuine character

$$
 \mu(x,y)=e(x)\eta(y)^{-1}.
$$

The inverse restricts to the splitting
$y\mapsto(\operatorname{rootSection}(h(y)),y)$ and inverts the result.
The splitting is continuous by `auxiliarySection_continuous` and the
coordinate swap. The forward map uses continuity of the lift sign. To
prove the inverse law for arbitrary genuine characters, divide a point by
the section at its second coordinate. The quotient lies in the kernel,
where genuineness already fixes the character.

For any $u\in F^\times$, `auxiliaryCocycleGenuineEquiv` parametrizes the
continuous auxiliary cocycles on $W_u$ by pairs $(\mu,b)$ with $\mu$ a
continuous genuine character of this pullback and $b\in\mathbb C^\times$.
It composes `auxiliaryCocycleEquiv` with the preceding equivalence. The
coordinate $b$ is the first coordinate of the cocycle at the odd lift.
The character `weilMu` restricts to the inverse first coordinate on the
split section and satisfies `IsComparingCharacter`, including the inverse
central character restriction. Two such characters agree exactly when
their $\eta$ agree, even across different $u$.

For continuous χ-data the root character `sectionRootChi` is continuous
by descent along the orbit quotient. `auxiliaryMu_rootChi` and the value
of `auxiliaryThirdTwo` give

$$
 \mu(x,y)=\operatorname{rootChi}(x)\,\Delta_{\mathrm{III}_2}(y).
$$

Thus `characterComparison` carries this root character to the **inverse**
of the auxiliary third term, by cancellation in `characterComparison_apply`.
For a non-norm $u$, `auxiliaryDeltaZero_withLift` expresses the five-term
factor as `withLift` times $\mu$ times the absolute discriminant factor
`rootFactor`. This holds for every internal lift over the same point by
`withLift_eq` and `auxiliaryDeltaZero_root`.
