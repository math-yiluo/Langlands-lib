# Pro-étale trace followed by pullback along a finite geometric torsor

This module states an identity on compactly supported pro-étale cohomology with
\(\overline{\mathbb{Q}}_\ell\)-coefficients for a finite geometric étale torsor. It does not
prove the identity.

## Deck transformations

Let \(X\) be a separated scheme of finite type over a field \(\Omega\) (`SeparatedFiniteType Ω`)
and \(Q\) a finite étale \(X\)-scheme with an action of a group \(\Gamma\) (an object of
`Action X.Etale Γ` whose structure map is finite). Write \(Y\) for its total scheme
(`torsorTotal X Q`) and \(\pi : Y \to X\) for its projection (`torsorProjection X Q`).

- `torsorDeck X Q γ` is the action of \(\gamma \in \Gamma\) on \(Y\) (`deck Q γ`), as an
  endomorphism of \(Y\) over \(\Omega\); `torsorDeck_left` records its underlying morphism of
  schemes.
- `torsorDeck_comp_torsorProjection`: \(\pi \circ \sigma_\gamma = \pi\), from `deck_comp`.
- `isIso_deck`: each \(\sigma_\gamma\) is an isomorphism, with inverse \(\sigma_{\gamma^{-1}}\).
  Hence \(\sigma_\gamma\) is finite, so proper; the module records this as an instance, together
  with the finiteness conditions (locally of finite type, quasi-compact, separated) of the
  structure map of \(Y\).

## The statement

`ProEtaleTorsorTracePullback ℓ Ω` says: for every \(X\) as above, every finite group
\(\Gamma\), every finite geometric torsor \(Q\) under \(\Gamma\) (`IsFiniteGeometricTorsor`) and
every bounded constructible complex \(M\) on \(X\) (`Realized ℓ X`), the composite

\[
R\Gamma_c(Y, \pi^* M) \xrightarrow{\ \mathrm{tr}_\pi\ } R\Gamma_c(X, M)
\xrightarrow{\ \pi^*\ } R\Gamma_c(Y, \pi^* M)
\]

of the trace `proEtaleTrace ℓ X Q hQ M` (with `hQ` the torsor hypothesis)
and the proper pullback `proEtalePullback ℓ π M` equals

\[
\sum_{\gamma \in \Gamma} \Bigl( R\Gamma_c(Y, \pi^* M) \xrightarrow{\ \sigma_\gamma^*\ }
R\Gamma_c(Y, \sigma_\gamma^* \pi^* M) \cong R\Gamma_c(Y, \pi^* M) \Bigr),
\]

where the first map is `proEtalePullback ℓ (torsorDeck X Q γ)` and the identification comes from
the composition isomorphism `boundedConstructibleUpperStarComp` for \(\sigma_\gamma\) and
\(\pi\), followed by the equality \(\pi \circ \sigma_\gamma = \pi\). These are morphisms in the
bounded derived category of \(\overline{\mathbb{Q}}_\ell\)-modules on the point
(`boundedConstructibleLowerShriek ℓ (toPoint _)` is \(R\Gamma_c\)).

`ProEtaleTorsorTracePullbackStatement` quantifies this over every prime \(\ell\) and every field
\(\Omega\) whose characteristic is a prime different from \(\ell\).

## Origin

This is the usual identity for a finite étale Galois covering. The trace uses
`proEtaleGaloisTrace` for the action `a ↦ deck Q a⁻¹`, and the proper pullback uses
the unit \(M \to \pi_* \pi^* M\). Finiteness of \(\pi\) gives \(\pi_! \simeq \pi_*\).
For a torsor under \(\Gamma\), the composite
\(\pi_* \pi^* M \to M \to \pi_* \pi^* M\) of Galois trace and unit is the sum over \(\gamma \in \Gamma\)
of the action of \(\sigma_\gamma\) on \(\pi_* \pi^* M\). Inversion permutes the terms.
The geometric description comes from
\(Y \times_X Y \cong \coprod_{\gamma \in \Gamma} Y\). The trace morphism is the one of SGA 4,
Exposé XVII, §6.2, used in Deligne, *Rapport sur la formule des traces*, SGA 4½. The pro-étale setting for \(\overline{\mathbb{Q}}_\ell\)-coefficients is that
of Bhatt–Scholze, *The pro-étale topology for schemes*, §6.8.

The module `Langlands.Geometry.LambdaAdicCohomologyTraceReduction` uses this statement as an
input.
