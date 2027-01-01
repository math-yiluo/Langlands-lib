# Logarithmic formula for the Jordan primitive mass

Write $P$ for projection of the adeles to an infinite completion at $w$ and
$m$ for the multiplicity of $w$. Let $\rho$ be additive Haar measure on the
adeles, $\sigma$ additive Haar measure at $w$, and $B$ the open unit ball at
$w$. For a test $f$ on the adeles times a parameter space of finite measure
$\kappa$, `jordanLogMass` is

$$
  \int \log(\|Px\|^m) f(x,k)\,d(\rho\times\kappa)(x,k).
$$

The real logarithm is taken to be zero at zero. The exceptional set $Px=0$
is null by `ae_infiniteProjection_ne_zero`.

For a continuous compactly supported test with `JordanArchCancellation`,
`jordanPrimitiveMass_eq_log` identifies the mass of `KPRankTwoJordanPeriodLimit`
with $\sigma(B)$ times this integral on the adeles times `jordanCompact`.
The scalar $\sigma(B)$ is positive and depends on the normalization of the
local primitive. The formula follows from the definitions of the primitive
and the dilation, as follows.

Fix $k$ and put $g(x)=f(x,k)$. Choose $R>0$ strictly bounding the local
radius on the supports of $g$ and of its primitive. The second support is
compact by `hasCompactSupport_jordanArchPrimitive`. The primitive is then
the negative integral in the dilation variable of `jordanDilationCut`.
By `integral_jordanDilationCut` one can use `jordanAnnulusCut` after
integrating also in $x$. For almost every $x$, `integral_jordan_annulus`
evaluates the new inner integral as

$$
  \sigma(B)\bigl(\log(R^m)g(x)-\log(\|Px\|^m)g(x)\bigr).
$$

Integrability of the annulus kernel and positivity of $\sigma(B)$ give
integrability of `jordanLogWeight`, the logarithmic term, by subtraction.
This part only needs the bound on the support of $g$. For the primitive,
`integral_eq_zero_of_jordanArchCancellation` removes the constant multiple
of the integral of $g$. The minus sign in the primitive leaves the positive
coefficient $\sigma(B)$.

For the product integral, choose a compactly supported continuous cutoff on
the adeles equal to one on the projection of the support of $f$. Apply
`integrable_jordanLogWeight` to the cutoff, pull back to the product with
the finite parameter measure and multiply by the bounded test. This proves
`integrable_jordanLogMass` and justifies applying Fubini in
`integral_integral_jordanArchPrimitive`.
