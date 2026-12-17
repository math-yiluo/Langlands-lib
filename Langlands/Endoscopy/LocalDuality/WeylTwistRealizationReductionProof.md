# Proof of the reduction for realizing elliptic Weyl twists

`weylTwistRealizationReduction` proves
[`WeylTwistRealizationReductionStatement`](WeylTwistRealizationReduction.md):
`NormalizerCocycleLiftStatement` and `NormalizerCocycleRealizationStatement`
imply `WeylTwistRealizationStatement`.

## The Lean proof

Fix $F$, $K$ and a quasi-split $G$, and let `hCG` be its connected reductive
structure `hG.isConnectedReductive`.

1. `nonempty_choice F G hCG` gives a `Choice F G` `a`; the proof returns it as
   the choice of `WeylTwistRealizationStatement`. Introduce the affineness
   instance of the base-changed cover, the index type, the root datum $P$
   with `IsRootDatumOf`, the action $\rho$ with its coweight condition, and the
   elliptic locally constant Weyl cocycle $w$.
2. The cover `a.cover` is simply connected
   (`a.isCover.isSimplyConnectedCover.isSimplyConnected`), hence semisimple and
   connected reductive, and `a.scInclusion` is a maximal torus
   (`Choice.scInclusion_isMaximalTorus`, from
   `Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof`).
3. `NormalizerCocycleLiftStatement` with $H$ the cover, $U$ the inverse image
   torus `a.scTorus` and the data of step 1 gives the locally constant cocycle
   $n$ and, by `choose`, automorphisms $\theta_\sigma$ with `IsNormalizingPoint`
   and $(\sigma\cdot\nu)\circ\theta_\sigma=
   \operatorname{coweight}(w(\sigma^{-1})\rho(\sigma^{-1}))(\nu)$.
4. `NormalizerCocycleRealizationStatement` with `a`, $n$ and $\theta$ gives a
   choice `b` and $e$ with
   $e((\sigma\cdot\nu)\circ\theta_\sigma)=\sigma\cdot e(\nu)$.

The proof returns `b` and `e`. For the required identity
$e(\operatorname{coweight}(w(\sigma)\rho(\sigma))\,\nu)=\sigma^{-1}\cdot e(\nu)$
it takes step 4 at $\sigma^{-1}$, rewrites its left side by step 3 at
$\sigma^{-1}$, and simplifies $(\sigma^{-1})^{-1}$ to $\sigma$ with `inv_inv`.
