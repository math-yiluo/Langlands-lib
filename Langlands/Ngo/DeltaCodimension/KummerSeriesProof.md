# Integral Kummer coordinates in the separable closure

`Langlands.Ngo.DeltaCodimension.kummerSeries` proves
[`KummerSeriesStatement`](KummerSeries.md). Let $k$ be algebraically closed,
$R=k[[t]]$, $F=k((t))$ and $\Omega=F^{\mathrm{sep}}$. Suppose the image of
$\ell$ in $k$ is nonzero and $\sigma\in\mathrm{Gal}(\Omega/F)$ acts by
multiplication by a specified primitive $\ell$-th root $\zeta\in k$ on
all $\ell$-th roots of $t$.

## The field and its degree

Since $\ell$ is invertible, separable closedness gives an $x\in\Omega$
with $x^\ell=t$. Set $L=F(x)$. In `radical_degree`, the minimal polynomial
of $x$ divides $T^\ell-t$, giving $[L:F]\leq\ell$. The restrictions to $L$
of the first $\ell$ powers of $\sigma$ give distinct $F$-embeddings into
$\Omega$. Indeed, their values $\zeta^i x$ on $x$ are distinct because
$x\ne 0$ and $\zeta$ is primitive. The bound `card_algHom_le_finrank`
therefore gives $[L:F]=\ell$.

For every other root $y$, the quotient $y/x$ is a power of $\zeta$.
Consequently any automorphism fixing $L$ fixes all these roots. Conversely,
fixing the roots implies fixing $x$, so the restriction to $L$ equals the
inclusion by `IntermediateField.adjoin_algHom_ext`. Thus the subgroup
fixing $L$ consists exactly of the elements $\tau$ satisfying
`ActsBy k τ ℓ 1`. In `radical_fixed`, the infinite Galois correspondence
identifies its fixed field with $L$.

## Integral image and rotation

The degree calculation allows `Langlands.LocalField.TameLaurent.coordinates`
to be applied to $L$. Write $S$ for the integral closure of $R$ in $L$.
The resulting coordinates give a generator $u$ with $u^\ell=t$ and an
isomorphism $S\simeq k[[X]]$ taking $u$ to $X$. In `from_coordinates`
the inverse isomorphism followed by the inclusions into $L$ and $\Omega$
gives the injection $e$. The coordinate identities `integerEquiv_C` and
`integerEquiv_base` give the prescribed constant map and identify the
inclusion of $R$ with expansion by $\ell$. The inclusion of $L$ into
$\Omega$ preserves and reflects integrality over $R$ by
`isIntegral_algHom_iff`. Hence the image of $e$ consists precisely of the
integral elements in the fixed field just computed.

The chosen $u$ may differ from $x$. The hypothesis on all roots gives
$\sigma(u)=\zeta u$ in $\Omega$. In `coordinate_rotation`, the automorphism
of $L$ supplied by `Langlands.LocalField.TameLaurent.generator` has the
same action on $u$. Because $u$ generates $L$, the two maps $L\to\Omega$
agree. The coefficient formula for this automorphism thus multiplies
coefficient $j$ by $\zeta^j$ under the given $\sigma$.

## Normalized order

For $b\ne 0$, `quotient_integral` shows that $e(a)/e(b)$ is integral over
$R$ exactly when $b\mid a$. Indeed, the quotient is fixed by the subgroup
above, so integrality places it in the image of $e$. Clearing denominators
and using injectivity gives divisibility. Conversely a quotient in the
series ring maps to an integral element.

For $a\ne 0$, use $e(X)^\ell=t$ to apply this criterion to both ratios in
`HasScaledOrder`. They are integral exactly when $a^\ell$ and $(X^m)^\ell$
are associates. Taking orders gives $\ell\,\mathrm{ord}(a)=\ell m$, and
$\ell>0$ permits cancellation. Conversely, a series of order $m$ factors as
$X^m$ times the unit `divXPowOrder` of that series. Taking $\ell$-th powers
gives the required association. For zero, `HasScaledOrder` fails its
nonvanishing condition and the series has order $\infty$. This proves
`scaled_order` for all series and all natural $m$.
