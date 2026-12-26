# Reduction of global vanishing to the finite levels

Module `Langlands.Endoscopy.Rigid.Global.GlobalVanishingReduction`.

The global rigid band $P_{\dot V}(\bar F)$ = `P ι (AlgebraicClosure F)` of [Band](Band.md) is the
inverse limit of the finite groups of points `LevelPoints ι i (AlgebraicClosure F)` over the
indices `i : Index F`, with projections `proj ι i`. This module shows that a map
$c : \Gamma \to P_{\dot V}(\bar F)$ is principal, $c(\sigma) = p^{-1}\cdot\sigma p$ for one
$p$, as soon as its projections to cofinally many finite levels are principal. This is the
passage to a single coboundary witness in the inverse limit that Kaletha's proof of
Proposition 3.4.6 (*Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, pp. 35–36) needs at the end; here it
is proved by compactness of the band. The namespace is `Langlands.Endoscopy.Rigid.Global`.

## Declarations

- `exists_principal_of_forall_level c hc`: let $c : \Gamma \to P_{\dot V}(\bar F)$ be any map
  such that for every index $i$ there are $j \ge i$ and $r$ in the points of level $j$ with
  $\mathrm{proj}_j(c(\sigma)) = r^{-1}\cdot\sigma r$ for all $\sigma$. Then there is
  $p \in P_{\dot V}(\bar F)$ with $c(\sigma) = p^{-1}\cdot\sigma p$ for all $\sigma$.
- `globalBandH1Vanishes_of_forall_level H`: if this hypothesis holds for every continuous
  crossed homomorphism $c$, then `GlobalBandH1Vanishes ι` holds
  ([GlobalVanishingStatement](GlobalVanishingStatement.md)).

## Proof

For an index $i$ let
$X_i = \{p \in P_{\dot V}(\bar F) : \mathrm{proj}_i(c(\sigma)) = \mathrm{proj}_i(p)^{-1}\cdot\sigma\,\mathrm{proj}_i(p) \text{ for all } \sigma\}$.

- $X_i$ is closed, as the preimage of a subset of a discrete space under the continuous map
  $\mathrm{proj}_i$.
- If $i \le j$ then $X_j \subseteq X_i$: apply the transition map, which is a
  $\Gamma$-equivariant homomorphism (`proj_transition`, `LevelPoints.transition_smul`). Since
  any two indices have a common refinement (`Index.common`), the family is directed.
- $X_i$ is nonempty: take $j \ge i$ and $r$ from the hypothesis, lift $r$ to $p$ by
  surjectivity of $\mathrm{proj}_j$ (`proj_surjective` in
  [FiniteFactorization](FiniteFactorization.md)); then $p \in X_j \subseteq X_i$.
- The band is compact, so the directed family of nonempty closed sets has a common point $p$
  (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`). Its coordinates
  satisfy the identity at every level, so $c(\sigma) = p^{-1}\cdot\sigma p$ in the inverse
  limit.
