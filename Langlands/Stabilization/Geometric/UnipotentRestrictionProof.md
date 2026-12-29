# Restriction and uniqueness of the measured row

`unipotentRestriction` treats ordinary tensor integrals at the two sets
of places in Arthur, *A stable trace formula I*, §2, pp. 30–34.

## The map on rationally represented classes

`GlobalKGroup.rationalClassAt_mono` first reads the common component from
equality of the tagged classes over $S$. A conjugating element over $S$
then restricts coordinatewise to a conjugating element over $V$. In
`GlobalKGroup.existsUnique_restrictLabels` this observation makes the
choice of representative for the restricted class immaterial. Every
label at $V$ has a rational unipotent representative whose class at $S$
lifts it. This proves surjectivity, and the prescription on these
representatives determines the map.

## The restricted orbital class

Let $E$ and $H$ index the rational labels at $V$ and $S$ by the factor
classes of the lifts $P$ and $Q$, respectively. The surjection $\pi$
on labels induces the surjection $\rho=E^{-1}\circ\pi\circ H$ on indices.
The unipotent factor $u=s^{-1}x$ of the representative of $Q_y$ is
rational and unipotent by its Jordan decomposition. The factorization
theorem `unipotentFactorization` puts its localization at $V$ in the
original class of $Q_y$. A pure representative of $u$ exists at $V$ by
localization and boundedness. Its orbital class therefore equals this
original class. The definition of $\rho$ gives the same tagged factor
class for $P_{\rho(y)}$, so `unipotentClass` identifies its orbital class
with that of the pure representative.

## Determining the coefficient

Apply `pair_apply` and `pair_orbital` to the two factors of $Q_y$. Its
basis evaluation is the product of the original basis evaluation with
the orbital integral $\sigma_{k_y}(g)$ at the added places. Write $r_x$
and $s_y$ for the ratios of the measured integrals $I^P_x$ and $I^Q_y$
to their basis distributions. Applying the two ratio laws gives
$$
 I^Q_y(f\otimes g)=
 \frac{s_y\,\sigma_{k_y}(g)}{r_{\rho(y)}} I^P_{\rho(y)}(f).
$$
Only $r_{\rho(y)}$ occurs in the denominator, and it is nonzero.
The original index set is finite and $E$ is injective, so the factor
classes are distinct. Thus `unipotentInterpolation` supplies a test
whose measured values at the original places are $1$ at a selected
index $x$ and $0$ elsewhere. Evaluating any expansion
$\sum_z a_z I^P_z(f)$ of the left side on this test gives $a_x$.
The displayed product gives zero for $x\ne\rho(y)$ and the indicated
ratio times $\sigma_{k_y}(g)$ for $x=\rho(y)$. In particular, the
entire row vanishes when $\sigma_{k_y}(g)=0$. Conversely, summing with
these coefficients gives the displayed product.
