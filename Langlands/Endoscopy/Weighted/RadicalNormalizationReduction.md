# The opposite discriminant and the radical Jacobian

This module concerns the two assertions of
[`RadicalNormalizationStatement`](RadicalNormalization.md), the
substitution after (6.2) in Arthur, *The local behaviour of weighted
orbital integrals*, pp. 251–252.

- `oppositeDeterminant` proves `OppositeDeterminantStatement` outright.
- `radicalIntegral_of_radicalChange` derives `RadicalIntegralStatement`
  from [`RadicalChangeStatement`](RadicalChange.md).
- `radicalNormalization_of_radicalChange` combines the two, so
  `RadicalChangeStatement` implies `RadicalNormalizationStatement`.

This file does not prove `RadicalChangeStatement`; it uses it only as a hypothesis.

## Inserting a commuting unipotent factor

Let $V$ be finite dimensional, $T,U\in\operatorname{End}V$ with $UT=TU$,
$U-1$ nilpotent and $\det(1-T)\ne0$.

- `det_one_sub_of_isNilpotent`: for nilpotent $N$ the characteristic
  polynomial is $X^{\dim V}$ (`IsNilpotent.charpoly_eq_X_pow_finrank`), and
  evaluating it at $1$ (`LinearMap.eval_charpoly`) gives $\det(1-N)=1$.
- `det_one_sub_mul`: $D=1-T$ is a unit by `LinearMap.isUnit_iff_isUnit_det`.
  Put $N=(U-1)T$. Since $T$ commutes with $U-1$, $N$ is nilpotent and
  commutes with $D$, hence with $D^{-1}$, so $D^{-1}N$ is nilpotent. The
  identity $1-UT=D\,(1-D^{-1}N)$ (by `noncomm_ring` after cancelling
  $DD^{-1}$) and the previous item give $\det(1-UT)=\det(1-T)$.

## The discriminant of $1\oplus T^{-1}\oplus T^{*}$

Now let $T$ be a linear automorphism of $V$, let $L$ be finite dimensional,
let $e:L\times(V\times V^{*})\simeq W$, and let $\sigma$ satisfy
$\sigma(e(m,x,y))=e(m,T^{-1}x,T^{*}y)$, where $T^{*}y=y\circ T$ is
`T.dualMap`.

`twistedDiscriminant F σ` is by definition `detModuloKernel (1 - σ)`, the
determinant on the quotient by the kernel. With
$C_1=1-T^{-1}$ on $V$ and $C_2=1-T^{*}$ on $V^{*}$, `twistedDiscriminant_opposite`
proceeds as follows.

1. Evaluating at $e(m,x,y)$ shows
   $1-\sigma=e\circ\bigl(0\times(C_1\times C_2)\bigr)\circ e^{-1}$.
2. `one_sub_symm`: $C_1=(-1)\cdot T^{-1}(1-T)$, so
   $\det C_1=(-1)^{\dim V}\det(T^{-1})\det(1-T)$ by `LinearMap.det_smul`.
3. `one_sub_dualMap`: $C_2$ is the transpose of $1-T$, so
   $\det C_2=\det(1-T)$ by `LinearMap.det_dualMap`.
4. Hence $\det(C_1\times C_2)=(-1)^{\dim V}\det(T^{-1})\det(1-T)^2$
   (`LinearMap.det_prodMap`). This is nonzero, so $C_1\times C_2$ is
   injective.
5. `detModuloKernel_conj` and `detModuloKernel_prodMap` from
   `Langlands.Endoscopy.Weighted.LeviDiscriminantProof` reduce
   `detModuloKernel (1 - σ)` to `detModuloKernel 0 * det (C₁ × C₂)`. The
   quotient of $L$ by the kernel of $0$ is the zero space, so
   `detModuloKernel_zero` gives the first factor $1$.

Thus
$$
D(\sigma)=(-1)^{\dim V}\det(T^{-1})\det(1-T)^2 .
$$
`twistedDiscriminantFactor_opposite` takes the residue-normalized absolute
value. It is multiplicative with $|-1|=1$, and `Real.sqrt_mul` and
`Real.sqrt_sq` give
$D(\sigma)^{1/2}=|\det T^{-1}|^{1/2}\,|\det(1-T)|$. `oppositeDeterminant`
rewrites $\det(1-T)$ as $\det(1-UT)$ by the first part.

## The integral

The hypotheses of `RadicalIntegralStatement` are in force, together with
`RadicalChangeStatement`. The proof of `radicalIntegral_of_radicalChange`
has five steps.

1. The rational Lie algebra of the smooth group $G$ is finite dimensional
   (`GroupScheme.Lie.finite_lieKernel_of_smooth`), hence so are
   `radicalSpace χ` and the summand $L$.
2. $U$ and $T$ commute. On the radical, $UTv=(\xi^{-1}a^{-1})\cdot v$ and
   $TUv=(a^{-1}\xi^{-1})\cdot v$ for the adjoint action, and $a\xi=\xi a$.
   `oppositeDeterminant` then applies with $\sigma=\operatorname{Ad}(a)$. The
   splitting hypothesis is the required action of $\sigma$ on
   $L\times(V\times V^{*})$.
3. Put $A=1-UT$. Then $Av=v-(a\xi)^{-1}\cdot v$ and
   $\det A=\det(1-T)\ne0$. `RadicalChangeStatement` at $z=a\xi$ gives
   $(c_{a\xi})_*du=|\det A|^{-1}du$.
4. `continuous_radicalChange`: in coordinates of rational points,
   $c_z(n)=(z^{-1}nz)^{-1}n$. This is continuous because rational points form a
   topological group (`rationalPoint_isTopologicalGroup`). Then
   `measurable_radicalChange` gives measurability for the Borel sets. The
   pushforward identity alone would not give this: for a nonzero measure,
   Mathlib's `Measure.map` along a map that is not almost everywhere
   measurable is a Dirac measure.
5. `integral_of_map_eq_smul`: if $c$ is almost everywhere measurable,
   $c_*\mu=k^{-1}\mu$ with $k>0$, $f=g\circ c$ almost everywhere and $g$ is
   integrable, then $g$ is integrable for $c_*\mu$
   (`Integrable.smul_measure`), hence $g\circ c$ and $f$ are integrable
   (`integrable_map_measure`). Also
   $\int f\,d\mu=\int g\,d(c_*\mu)=k^{-1}\int g\,d\mu$ by `integral_map`
   and `integral_smul_measure`.

With $k=|\det A|$, step 2 gives
$D(\operatorname{Ad}a)^{1/2}=|\det T^{-1}|^{1/2}k$, and `cancel_factor`
cancels $k$ against $k^{-1}$:
$$
D(\operatorname{Ad}a)^{1/2}\int f\,du=|\det T^{-1}|^{1/2}\int g\,du .
$$
