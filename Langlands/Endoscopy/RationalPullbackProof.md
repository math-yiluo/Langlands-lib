# Proof of the rational pullback laws

In `Langlands.Endoscopy.RationalPullback`, `rationalPullback` proves
[`RationalPullbackStatement`](RationalPullbackStatement.md) by combining
`pointwise` and `l2Comparison`. Both use the same evaluation of the
[operator in the rational chart](RationalPullback.md).

## Eliminating the rational choice

Write $t=\theta^{-1}(ga)$. The argument in $T_d(a)$ factors as
$\theta^{-1}(d^{-1})t$. Its first factor belongs to $\Gamma$ because
$d\in\Gamma$ and $\theta$ preserves $\Gamma$ in both directions.
Left invariance of $\phi$ and triviality of $\omega$ on $\Gamma$ give
`action_apply`, the identity

$$ (T_d(a)\phi)(g)=\omega(t)\phi(t). $$

The right side is independent of $d$, so extensionality gives equality of
the linear maps for any two choices. With identity automorphism and trivial
weight this also gives the ordinary right translation $R(a)$.

Replacing $a$ by $xa\theta(y)$ replaces $t$ by $\theta^{-1}((gx)a)y$.
The final $y$ contributes $\omega(y)$ to the weight and $R(y)$ on the
input function. Evaluating the output at $gx$ gives $R(x)$, proving
$T_d(xa\theta(y))\phi=\omega(y)R(x)T_d(a)R(y)\phi$.

Suppose $A\le Z(G)$ and $\phi(zg)=\chi(z)\phi(g)$ for $z\in A$.
Replacing $g$ by $\theta(z)g$ changes $t$ to $zt$. The two factors in
`action_apply` therefore contribute $\omega(z)$ and $\chi(z)$ respectively.
Eliminating $d$ first means this calculation needs no commutation in $G$.
If $\theta(A)=A$, given $z\in A$ take $w=\theta^{-1}(z)\in A$.
Transport at $w$ gives the factor $\chi(w)\omega(w)$, equal to $\chi(z)$
by the assumed character equation. Thus the output transforms by $\chi$.

## Comparison on the left quotient

On $Q=\Gamma\backslash G$, write $\bar\phi$ for `onQuotient Γ φ` and
$\bar\omega$ for `quotientUnitaryWeight Γ ω hω`. Let $\bar\theta$ be the
induced automorphism. The common step `compare` starts with any
$w\in L^2(Q,\nu)$ whose representative agrees with $\bar\omega\bar\phi$
almost everywhere. Pull this equality back along $\bar\theta^{-1}$ and
apply `twistOperator_coeFn`. Pull the resulting equality back along
$q\mapsto qa$ and apply `quotientRightRegular_coeFn`. The supplied measure
preservation of the inverse automorphism and all right translations
justifies both uses of `ae_eq_comp`. This yields

$$ (R(a) I_\theta w)(q)=(\bar\omega\bar\phi)(\bar\theta^{-1}(qa))
   \qquad(\nu\text{-almost everywhere}). $$

At every $q=\Gamma g$ the expression on the right is exactly the descent of
$T_d(a)\phi$ by `action_apply`. Lean checks this by quotient induction.

By hypothesis $\bar\phi=v$ almost everywhere. For the trivial character,
quotient induction gives $\bar\omega=1$ pointwise, so $w=v$ suffices for
the supplied measurable structure. In the weighted case the Borel structure
on $Q$ and continuity of $\omega$ allow taking $w=M_\omega v$.
Multiplying the representative equality by $\bar\omega$ and using
`quotientCharacterMultiplier_coeFn` verifies the premise of `compare`.
The resulting operator is $R(a)I_\theta M_\omega$.
