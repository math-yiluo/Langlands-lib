# Comparing an entry on full and cut Cartan regions

`orbitCapStability` proves `OrbitCapStability` by keeping the given
`OrbitEntrySeries` as the first field of the expansion. The two inputs are
`D.FiniteHeights` for the individual integrated entries and `S.OnFull m`
for the remainder on the full regions. The comparison follows directly
from `OrbitCartan.compact`, `OrbitCartan.cofinal` and `OrbitMatrix.continuous`.

## Measure and regions

Write $G$ for `rationalPoints X.G` and $Z$ for `fixedCenter X`. On the
Borel space $G/Z$ the measure is the image of `m.ν` on $Z\backslash G$
under `Induction.quotientInversion`, which sends $Zg$ to $g^{-1}Z$.
Compatibility gives regularity of `m.ν`. The inverse image of a compact
set under this homeomorphism is compact, so the image measure is finite
on compact sets. Closedness of $Z$ gives a Hausdorff quotient, where each
compact cut is Borel.

Fix a level $k$ and Cartan parameter $u$. Write $R$ for `C.frame.full k u`,
$H$ for `orbitMovingHeight X` and $R_E=R\cap H^{-1}(E)$ for the cut.
Applying cofinality to $\{H(q)\}$ for each $q\in R$ gives
$$
R=\bigcup_{b\in\mathbb Z}R_{\mathrm{cap}(b)}.
$$
The reverse inclusion follows from the definition of a cut. This countable
union proves measurability of $R$ without a separate measurability argument
for $H$.

## Exact comparison and ray limit

Let $a$ be `D.entry h f i j`. For **any** finite $E$ such that $a(q)=0$
when $H(q)\notin E$, one has $\mathbf 1_R a=\mathbf 1_{R_E}a$ pointwise.
Indeed, at heights in $E$ the two membership tests agree, and elsewhere
both products vanish. Continuity makes $a$ integrable on the compact
$R_E$. Applying `integrable_indicator_iff` and `integral_indicator` gives
integrability on $R$ and equality of the two integrals.

For the remainder choose $E$ from `D.FiniteHeights` for the fixed
$h,f,i,j$. At a translation $x=(u,b)$ the last coordinate of the ray
$x+n(v,1)$ is $b+n$, which tends to infinity. Eventually
$E\subseteq\mathrm{cap}(b+n)$, so the exact comparison applies at
the varying Cartan parameter $u+nv$. Subtracting the same
polynomial-exponential sum on both sides gives eventual equality of
the remainders. `Tendsto.congr'` transfers the limit at each fixed level.
The projection to the original series is definitionally equal to `S`,
including all coefficients and their character conditions. This argument
requires neither nested caps nor a limit in the level.
