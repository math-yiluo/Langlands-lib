# Changing the section of the central quotient

`Langlands.Endoscopy.RationalPullback.Central.changeSection` proves
[`ChangeStatement`](CentralPullbackStatement.md#changestatement). For a fixed
projection $\pi:Y=\Gamma\backslash G\to Q$ and measure $\nu$ on $Q$, the
unitary taking the coordinates of $s$ to those of $s'$ multiplies by

$$b(q)=p_s(s'(q)),\qquad p_s(y)=\chi(c_s(y)).$$

This comparison follows from the [section model](CentralPullback.md) of the
weighted pullback in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, printed pp. 1203–1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The argument uses $\chi(\theta z)=\chi(z)\omega(z)$ for $z\in A$ and works
without the additional normalization of $\chi_G$ on the fixed split centre.

## The two ends of a translation

Write $y=s'(\pi y)c_{s'}(y)$. Applying the [phase law](CentralPullbackCoordinates.md)
$p_s(yz)=p_s(y)\chi(z)$ gives `phase_mul_transition`,

$$p_{s'}(y)b(\pi y)=p_s(y).$$

At the starting point let $z=c_s(s'(q))$, so $s'(q)=s(q)z$ and
$\chi(z)=b(q)$. Centrality gives $s'(q)x=s(q)xz$. The projections agree,
and the ordinary translation phases satisfy

$$p_{s'}(s'(q)x)b(\pi(s(q)x))=b(q)p_s(s(q)x).$$

For the twisted translation put $t=\bar\theta^{-1}(s(q)a)$ and
$t'=\bar\theta^{-1}(s'(q)a)$. The inverse automorphism takes the shift $z$
to $w=\theta^{-1}z\in A$, so $t'=tw$ and $F_a(q)=\pi t=\pi t'$.
Using `quotientUnitaryWeight_rightTranslate` for the descended weight
$\bar\omega$, `multiplier_change` computes

$$\begin{aligned}
m'_a(q)b(F_a(q))
 &= \bar\omega(t')p_s(t') \\
 &= \bar\omega(t)p_s(t)\,\omega(w)\chi(w) \\
 &= b(q)m_a(q).
\end{aligned}$$

The case $a=1$ identifies the inverse twists on the base. The forward
twist sends $z$ to $\theta z\in A$, so its projection is also unchanged.
Together with the translation identity this transports all three clauses of
`Invariant`. Moreover $F_a$ is the composite of translation by $a$ on the
base followed by the inverse twist. Indeed, replacing $s(q)a$ by the
representative of its projection changes it by a central factor which still
projects away after inverse twisting. Hence $F_a$ preserves $\nu$.

## The unitary and the two actions

For an equivariant $\phi$, `restrict_change` evaluates `extend_restrict` at
$s'(q)$ to obtain $\bar\phi(s'(q))=b(q)\bar\phi(s(q))$. The complex value
of $b$ is measurable by composition and has norm one. Multiplication by it
therefore preserves a.e. strong measurability and the pointwise norm.
Applying `memLp_restrict_change` in both directions gives the equivalence of
square integrability.

`exists_transition_unitary` regards $b$ as an $L^\infty$ class and applies
Mathlib's `ContinuousLinearMap.holderₗ` to complex multiplication at
exponents $\infty,2,2$. This produces a complex linear map $M$ with
$Mv=bv$ almost everywhere. Equality of the pointwise norms almost everywhere
gives $\|Mv\|_2=\|v\|_2$. For surjectivity, `coordinates` supplies an actual
equivariant representative of any $w$ in the new section. Its restriction
to the old section defines a vector $v$, and the restriction formula gives
$Mv=w$. Thus $M$ defines a unitary $U$. The same restriction formula and
cancellation of $b(q)\ne 0$ give the two directions of `Represents` under $U$.

Finally, take either family in `Realizes`, with common base map $F$ and
multipliers $m,m'$. Measure preservation pulls the equality $Uv=bv$ back
along $F$. The two compositions then agree almost everywhere by

$$b(q)m(q)v(F(q))=m'(q)b(F(q))v(F(q)).$$

`Lp.ext` gives $UR(x)=R'(x)U$ and $UT_d(a)=T'_d(a)U$ for every choice of
parameters. Each use of the almost-everywhere formula fixes the vector and
parameters separately. The comparison applies to any supplied realizations
and does not require a construction of the actions.
