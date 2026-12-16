# Formal discs, trivializations and local arcs of sections

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), proof of Proposition 5.7.2, printed p. 103 (source
`ngo-2010-fundamental-lemma-published`), restricts a section $a$ of
$\mathfrak c_D$ over $\bar X=X\otimes_k\bar k$ to the truncated formal
neighbourhoods $\bar{\mathcal O}_{x_i}/\epsilon^{N_i}$ of distinct points $x_i$
and reads the result in coordinates. This file sets up that operation for an
arbitrary scheme $C$ over the curve.

Throughout, $X$ is a scheme over $\operatorname{Spec}k$ (an object of
`Over (Spec k)`), $K$ is a field and $t:\operatorname{Spec}K\to\operatorname{Spec}k$
a morphism; $X_K$ is `(family X (Over.mk t)).left`, the pullback of $X$ along $t$,
with projection `projection X (Over.mk t)` to $\operatorname{Spec}K$.

## Discs and trivializations

- `FormalDisc X t` is a morphism $\delta:\operatorname{Spec}K[[z]]\to X_K$ whose
  composite with the projection to $\operatorname{Spec}K$ is induced by the
  inclusion of constants $K\to K[[z]]$, and such that for every $m$ the
  composite $\operatorname{Spec}K[[z]]/(z^m)\to X_K$ is a closed immersion.
  For a $K$-point $x$ of a smooth curve this is a choice of uniformizer at $x$,
  identifying the completed local ring with $K[[z]]$.
- `FormalDisc.toCurve` composes $\delta$ with $X_K\to X$, and
  `FormalDisc.point` is the centre $\operatorname{Spec}K\to X$, the composite with
  the closed point $z=0$.
- `DiscTrivialization C δ J`, for $C$ over $X$, is an isomorphism from the
  pullback of $C$ along `δ.toCurve` to
  $\operatorname{Spec}K[[z]][y_j : j\in J]$ which commutes with the projections to
  $\operatorname{Spec}K[[z]]$.

## Local arcs

Let $\varphi:K\to\Omega$ be a field homomorphism and
$\sigma:\operatorname{Spec}\Omega\to\operatorname{Spec}k$ with
$\operatorname{Spec}\varphi\circ t=\sigma$ (hypothesis `hσ`).

- `FormalDisc.extend_condition` checks that the composite
  $\operatorname{Spec}\Omega[[z]]\to\operatorname{Spec}K[[z]]\to X$ (through
  `PowerSeries.map φ` and `δ.toCurve`) and the structure map
  $\operatorname{Spec}\Omega[[z]]\to\operatorname{Spec}\Omega\xrightarrow{\sigma}\operatorname{Spec}k$
  agree over $\operatorname{Spec}k$. The proof substitutes `hσ`, rewrites with
  the pullback square of $X_K$ and with `δ.over`, and compares the two ring maps
  $K\to\Omega[[z]]$ (`ext` and `simp`).
- `FormalDisc.extend` is the induced point $\operatorname{Spec}\Omega[[z]]\to X_\Omega$
  of the fibre over $\sigma$, and `FormalDisc.extend_parameter` checks that a
  section $s$ of $C$ over $X_\Omega$ (`Parameter X C (Over.mk σ)`) composed with it
  lies over `δ.toCurve`, by `Over.w s` and `pullback.lift_snd`.
- `localArc φ δ hσ τ s : J → Ω[[z]]` maps $\operatorname{Spec}\Omega[[z]]$ into the
  pullback of $C$ along `δ.toCurve`, composes with the trivialization `τ.iso`, and
  reads off the image of each coordinate $y_j$ through `Spec.preimage`. It is the
  arc of $s$ at the disc in the coordinates of `τ`.
- `jetTuple φ hσ δ τ s` takes discs $\delta_i$ ($i<n$) with trivializations
  $\tau_i$ and returns, at $(i,j,m)$ with $m<N$, the coefficient of $z^m$ in the
  $j$-th coordinate of the local arc at $\delta_i$; that is, the arcs truncated
  modulo $z^N$, one block for each disc.
- `spec_id_comp` records $\operatorname{Spec}(\mathrm{id}_K)\circ t=t$, the
  hypothesis used for $\Omega=K$.
- `pointSection e b hb`: if `e` identifies the functor represented by a scheme $A$
  over $k$ with the functor of sections `base X C`, an $\Omega$-point $b$ of $A$
  over $\sigma$ classifies a section of $C$ over $X_\Omega$, obtained by pulling back
  the universal section `evaluation X e` along $b$.

The definitions do not assume that $X$ is a curve, that $K$ is algebraically
closed, or that $C$ is linear; those hypotheses enter in
`Langlands.Ngo.Hitchin.JetInterpolation`.
