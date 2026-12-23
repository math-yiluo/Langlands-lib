# Conjugacy of the χ-data embeddings for different choices

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §2.1 (Tits representatives), §2.5 (the cochain $r_p$ and its
independence of the choices up to a coboundary) and §2.6 (the embedding
$\xi_T(w) = r_p(w)\, n(\omega_T(\sigma)) \times w$, determined up to $\hat T$-conjugacy).

The module `Langlands.Endoscopy.TransferFactor.ChiEmbedding` defines the matrix parts of
χ-data embeddings: `IsChiEmbedding grp P b ρX ρY q χ j x s₀ c` says that
$c(w) = j(r_p(w))\, m_w\, s_0(w)$ for all $w \in W$, where $r_p$ is the cochain
`chiCochain` of LS (2.5) for the gauge `basePositive P b` and *some* system of choices
$(\Lambda, S, v_0, v_1)$ satisfying `IsChiChoice`, and $m_w$ is *some* dual Tits
representative of $\omega_T(\sigma_w)$ (`IsGaloisWeylTwist`). Two such matrix parts for the
same χ-data $\chi$ and the same Γ-splitting $(j, x, s_0)$ may therefore come from different
choices and different Tits witnesses. This file states that they are conjugate by the dual
torus; this is clause (2) of `IsChiEmbeddingCoherent` in
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingCoherence`.

## Definitions

- `IsDualTitsRigid grp P b j x`: for all Weyl group elements $\omega, \omega'$ of $P$ and
  all $m, m' \in \mathrm{GL}_n(\mathbb{C})$ with `IsDualTitsElement grp P b j x ω m` and
  `IsDualTitsElement grp P b j x ω' m'`, if $m\, j(t)\, m^{-1} = m'\, j(t)\, m'^{-1}$ for every
  $t \in \hat T$, then $m = m'$.

  Mathematical origin: in a dual group, $m$ and $m'$ act on the maximal torus
  $\mathcal T = j(\hat T)$ through $\omega$ and $\omega'$; the Weyl group acts faithfully on
  $\mathcal T$, so equal actions give $\omega = \omega'$, and by Tits' theorem the product
  $n(s_{i_1}) \cdots n(s_{i_r})$ over a reduced word for $\omega$ does not depend on the
  reduced word (LS §2.1). In the matrix models of the Library this is a property of the
  splitting data, so it is a hypothesis here.

## Statement

`ChiEmbeddingConjugacyStatement` (universes `u v w x y` for $W$, the index type $\iota$ of
the roots, $X$, $Y$ and $\Gamma$) is the implication

`ChiChoiceChangeStatement` $\to$ for every group $W$, matrix model
`grp : Subgroup (ComplexGL n × W)`, root pairing `P : RootPairing ι ℤ X Y` with `[Fintype ι]`
and base `b`, group $\Gamma$ with representations $\rho_X$, $\rho_Y$ on $X$ and $Y$, homomorphism
$q : W \to \Gamma$, function $\chi : X \to W \to \mathbb{C}^\times$, homomorphism
$j : \hat T = \mathrm{Hom}(Y, \mathbb{C}^\times) \to \mathrm{GL}_n(\mathbb{C})$, maps
$x_i : \mathbb{C} \to \mathrm{GL}_n(\mathbb{C})$ and section $s_0 : W \to \mathrm{GL}_n(\mathbb{C})$:
if

- `IsGaloisRootPairing ρX ρY P` (the Galois actions are compatible with $P$),
- `IsDualSplitting grp P b j x s₀` ($(j, x, s_0)$ is a Γ-splitting), and
- `IsDualTitsRigid grp P b j x`,

then for all $c, c' : W \to \mathrm{GL}_n(\mathbb{C})$ with
`IsChiEmbedding grp P b ρX ρY q χ j x s₀ c` and `IsChiEmbedding grp P b ρX ρY q χ j x s₀ c'`
there is $h \in \hat T$ with $c'(w) = j(h)\, c(w)\, j(h)^{-1}$ for all $w \in W$.

The hypothesis `ChiChoiceChangeStatement` (module
`Langlands.Endoscopy.TransferFactor.ChiChoiceChange`) is LS §2.5, p. 18: the cochains $r_p$ of
two systems of choices differ by a 1-coboundary, $r'_p(w) = h\, r_p(w)\, (w h)^{-1}$. It is taken
at the universes at which it is applied: `ChiChoiceChangeStatement.{u, y, v, w, x}`. This file
states the result and does not prove it.

## Mathematical argument (LS §2.6)

Write $c(w) = j(r_p(w))\, m_w\, s_0(w)$ and $c'(w) = j(r'_p(w))\, m'_w\, s_0(w)$. Both $m_w s_0(w)$
and $m'_w s_0(w)$ act on $\mathcal T$ as $\sigma_w$, and conjugation by $s_0(w)$ maps
$\mathcal T$ onto itself, so $m_w$ and $m'_w$ act alike on $\mathcal T$ and are equal by
rigidity. With $h$ from LS §2.5, moving $j(\sigma_w h)^{-1}$ across $m_w s_0(w)$ turns it into
$j(h)^{-1}$, which gives $c'(w) = j(h)\, c(w)\, j(h)^{-1}$.
