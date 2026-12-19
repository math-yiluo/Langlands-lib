# The normalized constant term on Schwartz–Bruhat tests

The module `Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest` proves
`ParabolicTestStatement` of
[normalized parabolic descent](ParabolicIntegral.md) as the theorem
`Langlands.Endoscopy.SimultaneousTransfer.parabolicTest`. For a
`ParabolicChart B C` and a group homomorphism $\omega:G\to\mathbb C^\times$
with $g\mapsto\omega(g)$ continuous, the function

$$
 y\longmapsto \mathrm{root}(y)\int_{U\times K}\omega(k)\,
 f\bigl(k^{-1}\,j(y)u\,k\bigr)\,du\,dk
$$

(`ParabolicChart.constant ω f`) is a Schwartz–Bruhat function on $Y$ for every
Schwartz–Bruhat function $f$ on $X$, and $f\mapsto$ `constant ω f` is complex
linear. Here $k^{-1}xk$ is the conjugation `B.conj k x` of the twisted space and
$j(y)u$ is `B.right (P.j y) u`. All declarations below are in the namespace
`Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart`, except
`parabolicTest`.

## The compact set controlling the support

Let $S$ be the closed support of $f$, which is compact. `conjPreimage S` is the
set of $(y,u)\in Y\times U$ with $j(y)u\in T$, where $T$ is the image of
$K\times S$ under $(k,x)\mapsto kxk^{-1}$ (`B.conj k⁻¹ x`).

- `continuous_conj` proves that $(g,x)\mapsto g^{-1}xg$ is jointly continuous
  on $G\times X$, from the continuity of the two actions in `B.IsTopological`
  and of inversion in $G$. Hence $T$ is compact, since $K$ (`P.compact`) and
  $S$ are.
- `isCompact_conjPreimage`: the map $(y,u)\mapsto j(y)u$ is a closed embedding
  (`P.product`), hence proper, so the preimage `conjPreimage S` of the compact
  $T$ is compact.
- `mem_conjPreimage` and `mem_conjPreimage_tsupport`: if
  $f(k^{-1}j(y)uk)\neq0$ for some $k\in K$, then $k^{-1}j(y)uk\in S$ and
  $j(y)u=k\,(k^{-1}j(y)uk)\,k^{-1}\in T$ (`conj_inv_conj`, from
  `TwistedSpace.conj_mul` and `conj_one`), so $(y,u)\in$ `conjPreimage S`.

Write $Q$ for `conjPreimage S`. The integrand at $(y,u,k)$ vanishes unless
$y$ lies in the first projection $\mathrm{pr}_1(Q)$ and $u$ in the second
projection $\mathrm{pr}_2(Q)$; both projections are compact. This bound is
uniform in $k$ and in the other variable.

`continuous_j` proves that $j$ is continuous: $j(y)=j(y)\cdot1$ is the closed
embedding restricted to $Y\times\{1\}$. With it, `continuous_conjRight` proves
that $(y,u,k)\mapsto k^{-1}j(y)uk$ is continuous on $Y\times U\times K$.

## Integrability, support and local constancy

- `integrable_constant`: for fixed $y$ the integrand
  $(u,k)\mapsto\omega(k)f(k^{-1}j(y)uk)$ is continuous on $U\times K$, because
  $\omega$ and $f$ are continuous, and it vanishes outside the compact set
  $\mathrm{pr}_2(Q)\times K$, so it has compact support (`U × K` is Hausdorff
  since $G$ is). Haar measures are finite on compact sets, and so is the
  product `P.du.prod P.dk`. Since $G$ is second countable, so are the subgroups
  $U$ and $K$, so open subsets of $U\times K$ are measurable for the product
  σ-algebra and the continuous integrand is measurable. Mathlib's
  `Continuous.integrable_of_hasCompactSupport` gives integrability.
- `integrand_eq_zero`, `support_constant_subset` and
  `hasCompactSupport_constant`: if $y\notin\mathrm{pr}_1(Q)$ the integrand
  vanishes identically, so the support of `constant ω f` lies in the compact
  set $\mathrm{pr}_1(Q)$. As $Y$ is Hausdorff, `constant ω f` has compact
  support.
- `isLocallyConstant_constant` is a compact-tube argument, as for
  `Langlands.HarmonicAnalysis.SchwartzBruhat.characterAverageIntegral_isLocallyConstant`.
  The function $(y,u,k)\mapsto f(k^{-1}j(y)uk)$ is locally constant on
  $Y\times U\times K$, as $f$ is locally constant and the inner map continuous.
  Fix $y_0$. For each point of the compact set $\mathrm{pr}_2(Q)\times K$ it is
  constant near $(y_0,u,k)$, and so is $(y,u,k)\mapsto f(k^{-1}j(y_0)uk)$.
  Mathlib's `IsCompact.eventually_forall_of_forall_eventually` then gives a
  neighbourhood $V$ of $y_0$ such that for $y\in V$ the two integrands agree on
  $\mathrm{pr}_2(Q)\times K$. Outside it both vanish, because
  $u\notin\mathrm{pr}_2(Q)$. Since `P.root` is locally constant
  (`P.smooth`), shrinking $V$ makes `constant ω f` constant on $V$.

Continuity of $\omega$ is used only for integrability: the support and local
constancy statements hold for every homomorphism $\omega$.

## The linear map and the theorem

`constantTest ω hω` packages `constant ω f` with the last two properties as an
element of `SchwartzBruhat Y`. Additivity is additivity of the Bochner integral
for the two integrable integrands of `integrable_constant`, followed by
distributivity of the factor `root y`. Homogeneity pulls the scalar out of the
integral with `integral_const_mul`. Its evaluation law `constantTest_apply`
holds by `rfl`.

`parabolicTest` takes `constantTest ω hω` as the required map, whose values
agree with `constant` by definition. Uniqueness holds because a linear map into
`SchwartzBruhat Y` is determined by the values of its images, which are
prescribed by `constant`.

## Hypotheses used

From the hypotheses of `ParabolicTestStatement`, the proof uses: `G` a
Hausdorff, second countable topological group with its Borel σ-algebra, `Y`
Hausdorff, continuity of $\omega$, and from the chart the continuity of the two
actions of `G` on `X` (`P.ambient`), the closed embedding `P.product`, the
compactness of `K` (`P.compact`), the Haar property of `P.du` and `P.dk` (only
through finiteness on compact sets) and the local constancy of `P.root`
(`P.smooth`). Local compactness of `G` and the Hausdorff property of `X` are
not used, and neither are the remaining fields of the chart, such as the
modulus relation `P.modulus` or the positivity of `P.root`.
