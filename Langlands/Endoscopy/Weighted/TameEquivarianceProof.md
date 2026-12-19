# Equivariance of the tame sections: proof

`Langlands.Endoscopy.Weighted.tameEquivariance` proves
`TameEquivarianceStatement` from [TameEquivariance](TameEquivariance.md),
with the universes of $F$ and $k$ independent and no hypothesis beyond
those of the statement. Together with `TameGrading.reduce_onPiece` in the
same statement module it gives equivariance of the reductions of all
filtration pieces.

Fix a `TameGrading` $P$ of a `TameFrame` $B$, write $p=\operatorname{char}k$,
$q=|k|$, $\mathcal O$ for `fixedFieldIntegers F` (the integers of the maximal
unramified extension), $[z]$ for `P.teich z`, and let $\sigma$ realize
$\tau=(\gamma,\zeta)$ in the sense of `TameOperator.Realizes`. Let
$r=n/e$ in lowest terms with $p\nmid e$, where $n$ may be negative. The
mathematics follows Waldspurger, *Endoscopie et changement de
caractéristique*, §1.3 (preprint p. 7): the action on a chosen root of the
uniformizer is multiplication by a root of unity, and a prime-to-$p$ root
of unity is determined by its residue.

## The section in coordinates

`sectionAt_eq` rewrites `P.sectionAt_val` inside the tame field:
$s_r(z)=\pi_e^{\,n}\,[z]$, with $\pi_e$ = `B.rootElement e` and $[z]$
included by `B.fromUnramified`. The integral power is transported through
the inclusion of `B.tameField` into the separable closure by `map_zpow₀`.

## Zero coefficient

For $z=0$, `teich_zero` gives $[0]=0$, so both sides are $0$, since
$\tau$ acting on the graded line is additive.

## Nonzero coefficient

`Realizes` supplies $u,y\in\mathcal O$ with
$\sigma(\pi_e)=u\,\pi_e$, residue of $u$ equal to $\zeta_e$, and
$\sigma([z])=y$, residue of $y$ equal to $\gamma(z)$ (by `residue_teich`).

* `rootElement_ne_zero`: $\pi_e\neq0$, since $\pi_e^{\,e}=\pi$ and
  $\operatorname{ord}\pi=1$ excludes $\pi=0$.
* `root_ratio_pow`: $u^e=1$. Indeed $\sigma$ fixes $\pi=\pi_e^{\,e}\in F$,
  so $u^e\pi_e^{\,e}=\pi_e^{\,e}$; cancel $\pi_e^{\,e}$ and use injectivity
  of the inclusions of $\mathcal O$ and of the maximal unramified extension.
* `image_pow_eq_one`: if $[z]^{q^m-1}=1$ (`teich_order`, $m>0$), then
  $y^{q^m-1}=1$, applying $\sigma$ and the same injectivity.

Thus $u$ is a unit of $\mathcal O$, and `IsUnit.unit` gives the integral
power $u^n$ in $\mathcal O^\times$ for every sign of $n$. Set $w=u^n y$.
`map_units_zpow` (a ring map into a field commutes with integral powers of
units) identifies $w$ with $u^n y$ in the field and computes its residue.
By `TameOperator.onGrade_apply`, the target coefficient is
$z'=\zeta_e^{\,n}\gamma(z)$, nonzero by `onGrade_injective`, so
`teich_order` gives $m'>0$ with $[z']^{q^{m'}-1}=1$.

Let $K=e(q^m-1)(q^{m'}-1)$. Then $w^K=1$ and $[z']^K=1$, and both have
residue $z'$ after the identification `B.residue`. In $k$ one has $q=0$, so
`card_pow_sub_one_cast` gives $q^m-1=-1$, and $K=e\neq0$ in $k$ because
$p\nmid e$ (`ringChar.spec`). Through `B.residue` and the injective map
$k\to\bar k$, `tame_order_ne_zero` shows that $K$ is nonzero in the residue
field of $\mathcal O$.

`eq_of_pow_eq_one_of_residue_eq` is the uniqueness of prime-to-$p$ roots of
unity with a prescribed residue, in any local ring: if $a^K=b^K=1$ and $a,b$
have the same residue, then
$$
\Big(\sum_{i<K}a^i b^{K-1-i}\Big)(a-b)=a^K-b^K=0,
$$
and the sum has residue $K\bar a^{K-1}\neq0$, since $a$ is a unit. So the sum
is a unit and $a=b$. Hence $[z']=w=u^n y$.

## Conclusion

Applying $\sigma$ to $\pi_e^{\,n}[z]$ gives
$$
\sigma(\pi_e)^n\,\sigma([z])=(u\,\pi_e)^n\,y=\pi_e^{\,n}\,(u^n y)
=\pi_e^{\,n}\,[\zeta_e^{\,n}\gamma(z)]=s_r(\tau\cdot z),
$$
using `map_zpow₀` and `mul_zpow` for the integral power, which is the
identity of `TameEquivarianceStatement` in `B.tameField`.
