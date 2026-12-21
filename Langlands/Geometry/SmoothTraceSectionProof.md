# Splitting the smooth trace by adjunction

`Langlands.Geometry.smoothTraceSection` proves
[`SmoothTraceSectionStatement`](SmoothTraceSection.md). The key observation
is that a section $s$ of $p$ puts $\mathbf 1_S$ in the essential image of
$Rp_!$. Indeed, the composition and identity isomorphisms for exceptional
pushforward give
$$
i\colon Rp_!Rs_!\mathbf 1_S \simeq R(p\circ s)_!\mathbf 1_S
   \simeq R(\mathrm{id}_S)_!\mathbf 1_S \simeq \mathbf 1_S.
$$
Lean uses `boundedConstructibleLowerShriekComp_padicAlgCl` in reverse,
transports along the section equation and applies
`boundedConstructibleLowerShriekId`.

The lemma `splitCounitOfIso` works for any adjunction $L\dashv R$ with
counit $\varepsilon$. Given isomorphisms $i\colon LA\simeq Y$ and
$e\colon RY\simeq T$, let $u\colon A\to RY$ be the adjoint of the forward
map of $i$. Define
$$
\sigma\colon Y\xrightarrow{i^{-1}}LA\xrightarrow{L(e\circ u)}LT.
$$
By functoriality, $e^{-1}$ cancels $e$. The inverse adjunction bijection
sends $u$ back to $i$, so
$$
\varepsilon_Y\circ L(e^{-1})\circ\sigma
 = \varepsilon_Y\circ L(u)\circ i^{-1}
 = i\circ i^{-1}=\mathrm{id}_Y.
$$

Apply this lemma to $Rp_!\dashv p^!$ with $A=Rs_!\mathbf 1_S$ and
$Y=\mathbf 1_S$ in the bounded constructible categories. Smooth purity gives
$e\colon p^!\mathbf 1_S\simeq \mathbf 1_X(d)[2d]$. By the definition of
`AlgebraicGeometry.ProEtale.CondensedRing.trace`, the map
$\varepsilon_Y\circ Rp_!(e^{-1})$ is precisely $\operatorname{Tr}_p$.
Thus $\sigma$ is a right inverse to the smooth trace.
