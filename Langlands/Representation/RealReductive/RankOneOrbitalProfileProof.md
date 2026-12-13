# Finite-order profiles for the rank-one orbital integrals

`Langlands.RealReductive.rankOneOrbitalProfile` proves
`RankOneOrbitalProfileStatement`. The proof uses the Lie algebra fiber
measures of `HarrisShelstadRankOneOrbitalLimit` and the individual sheets
of `UnitaryRankOneSheetProfile`. The motivation from the group calculation
in Knapp (1986), §XI.3, p. 398, is described on the statement page.

## From the angular integral to two primitives

Write $k$ for the external parameter, $x$ for the axial coordinate, and
$r$ for the signed polar radius. The angular integral of
$\varphi(k,x,r e^{i\theta})$ over $(-\pi,\pi)$ is smooth in $(k,x,r)$ by
joint smoothness and integration over a fixed interval. Replacing $r$ by
$-r$ translates the angle by $\pi$. The integral over a full period is
unchanged. Apply `exists_contDiff_of_even_sq` with parameters $(k,x)$ to
obtain a jointly $C^n$ function $G((k,x),s)$ equal to the angular integral
at radius $\sqrt s$ for $s\ge 0$.

Choose $R>0$ bounding $|x|$ on a compact support of $\varphi$, uniformly
in the other coordinates. Define

$$U(y,k,s)=\tfrac12\int_{-R}^y G((k,x),x^2-s)\,dx,\qquad
A(k,t)=-U(t,k,t^2),\qquad B(k,s)=U(R,k,s).$$

These functions are jointly $C^n$. The interval lemmas specialize the
argument of `SmoothIntervalParameterIntegral` to finite order. On a fixed
compact interval, `contDiffOn_compactFamily_of_joint` gives $C^n$ dependence
in the sup norm, and integration is continuous linear. Affine substitution
from $[0,1]$ handles a variable upper endpoint.

## Checking the orbit formulas

`profiles_of_axial` checks the formulas when $0<|t|<R$.
The factor $1/2$ comes from the fiber measure. The magnitude of the
multiplier cancels the inverse square root in the normalized integral.

* For $t>0$, `smul_rankOneNormalizedOrbitIntegral_eq_sheetProfile` gives
  the half angular integral integrated from $t$ to $R$. On that interval
  $x^2-t^2\ge0$, so this is $U(R,k,t^2)-U(t,k,t^2)$.
* For $t<0$, `rankOneNormalizedOrbitIntegral_neg_axis` gives the positive
  sheet at $-t$ with reflected test. Negating the axial variable gives
  the interval $[-R,t]$. The signed multiplier leaves the minus sign in
  $-U(t,k,t^2)$.
* On the split orbit, `rankOneNormalizedOrbitIntegral_split` and
  `fiber_eq_split` give the entire interval $[-R,R]$ with squared radius
  $x^2+|t|^2$. The result is $U(R,k,-t^2)$.

Thus values of the extension at negative squared radius cancel in the
positive-sheet difference and never enter the other two formulas. The
condition $|t|<R$ holds on a neighborhood of the origin, and the identities
require no assertion about the singular orbit at $t=0$.
