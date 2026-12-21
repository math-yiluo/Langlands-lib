# The elliptic SL₂ cover comparison on matching regular elements

`Langlands.Endoscopy.Cover.EndoscopicSL2.ComparisonStatement` is the
matrix specialization of Kaletha, *Covers of reductive groups and
functoriality*, §§4.2–4.3, (4.2.1) and (4.3.1)–(4.3.4), and §4.5,
Proposition 4.5.1, Remark 4.5.2 and the calculation through (4.5.1),
pp. 61–63 and 65–67 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

## Points, lift signs and the pinning

Put $E=F(\sqrt d)$, $H(F)=E^1$, $H_1(F)=E^\times$ and $h(y)=y/\bar y$.
Use the [symmetric coroot cover](EndoscopicSL2.md) in the coordinates of
`EllipticSL2.rootCover`. Write $p=(z,[a])$, where $h(a)=z^2$ and the
class is taken modulo scalar norms. In the splitting $z\mapsto(z,[z])$,
write $e(p)=\kappa(a/z)$ with $\kappa$ the quadratic norm sign.
`LocalClasses d` from `EllipticSL2.Local` supplies the norm quotient and
rational classes on the regular trace fibre. The real and nonarchimedean
instances are the first two clauses of `LocalStatement`.

For an internal lift $q=(z,[a'])$ and pinning scale $t$,
`EllipticSL2.pinnedRoot t q δ` is the sign of the splitting term for
$a'-\bar a'$ times the relative class sign. It is zero off `Matches`,
which requires nonzero imaginary coordinate and equal traces. For a match
with $z=A+B\sqrt d$, `pinnedRoot_eq` gives

$$
 P_t(q,\delta)=\kappa(-1)\kappa(t)\kappa(B)
               \operatorname{classSign}(z,\delta)e(q).
$$

The matrix splitting calculation is in `EllipticSL2.Splitting`. The
relative sign uses the entry $\delta_{12}/B$ in `EllipticSL2.Local`.
The relative invariant of (4.2.1) is inverse to that of Kottwitz–Shelstad
§5.3, which leaves this quadratic sign unchanged. The calculation here
uses these matrix signs. The identification of a geometric transporter
pairing with this sign is the separate `EllipticSL2.KappaStatement`.

`invH` is $e(q)e(p)$ in the two splittings. The statement checks this
choice by the character quotient on p. 66 for **every** internal lift.
`withLift` uses the inverse in (4.3.3), hence is $P_t(q,\delta)^{-1}
e(q)e(p)$, with inverse of zero taken as zero. Its value is $P_t(p,\delta)$,
independent of $q$. This is genuine, and replacing $t$ by $bt$ scales it
by $\kappa(b)$.

## Comparison with the auxiliary factor

Use the [auxiliary embedding](EndoscopicSL2Aux.md) and
[relative Weil formulas](EndoscopicSL2Weil.md). With twist indexed by
$\eta$ the section parameter of $\mu_1$ is $\eta^{-1}$. `IsMu` specifies
this restriction and the quadratic sign on the covering kernel. On the
pullback $h(y)=z$ these characterize

$$
 \mu_1(y,p)=e(p)\eta(y)^{-1},\qquad
 \lambda_1(b)=\eta(b)\quad(b\in F^\times).
$$

In particular the untwisted section gives $\mu_1=e(p)$. The character
on the scalar subgroup is $\lambda_1^{-1}$ as in Remark 4.5.2.
For the a-datum $2s\sqrt d$ and positive χ-datum $\chi$, `classicalValue`
uses the product

$$
 \kappa(4dst)^{-1}\,\Delta_{II}\,\operatorname{classSign}(z,\delta)^{-1}
 \,(\chi(y)^2\eta(y))^{-1}.
$$

The last factor is `thirdTwo`, defined through the Langlands–Shelstad
χ-cochain. The statement equates this function with `pinnedAuxiliary`
for $\theta=(\chi|_{E^1})^{-1}$ and $\rho=\eta^{-1}$. It gives the
product $P_t(p,\delta)\mu_1(y,p)$ for every lift, independent of $s$,
$\chi$ and the choice of nonnorm in the relative Weil presentation.
The scalar transformation of the descended function is explicit.
For the internal lift the identity uses `rootChi`, which equals
$\Delta_{II}$ for the corresponding a-datum by `deltaII_of_representative`.
The statement includes existence of a nonnorm and an **algebraic** χ-datum
and holds for all such characters. It makes no automatic continuity claim.

For the virtual character $1-\kappa$, the Whittaker multiplier is written
$L^{-1}$ as in `EllipticSL2.Classical`. In Kaletha's convention the
orbital integrals include the Weyl discriminant. Restoring $\Delta_{IV}$
means multiplying by `rootFactor v δ`, the square root of the absolute
value of $\operatorname{tr}(\delta)^2-4$. For $L^2=\kappa(-1)$ the result
is $\kappa(t)$ times `EllipticSL2.factor v L` at $(h(y),\delta)$ times
$\eta(y)^{-1}$. The identity treats $L$ as a scalar with the indicated
square and does not evaluate an epsilon factor.
