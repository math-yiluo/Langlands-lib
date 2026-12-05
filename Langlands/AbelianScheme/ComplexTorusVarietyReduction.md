# Riemann's theorem for complex tori from Lefschetz's and Chow's theorems

Module `Langlands.AbelianScheme.ComplexTorusVarietyReduction`, namespace
`Langlands.AbelianScheme`.

## Main declaration

`complexTorusVarietyStatement_of_thetaEmbedding hA hB hC` is the implication

```text
ComplexTorusThetaEmbeddingStatement →
  ProjectiveSubmanifoldAlgebraicityStatement →
    HolomorphicAnalyticStatement →
      ComplexTorusVarietyStatement
```

- `ComplexTorusThetaEmbeddingStatement` (module
  `Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement`) is Lefschetz's
  embedding theorem on the universal cover. For a discrete full lattice `Λ` with
  an integral Riemann form, there is an everywhere complex differentiable
  `θ : ℂ^d → ℂ^{N+1}` without zeros. `θ z` and `θ w` are proportional exactly
  when `z - w ∈ Λ`, and `fderiv ℂ θ z v ∈ ℂ · θ z` only for `v = 0`.
- `ProjectiveSubmanifoldAlgebraicityStatement` (module
  `Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldStatement`) is
  Chow's theorem for compact complex submanifolds of projective space. An
  injective analytic immersion `φ` of a compact analytic manifold `M` of
  dimension `d` into the complex points of projective `N`-space factors as an
  analytic diffeomorphism `ψ : M ≃ X(ℂ)` followed by a closed immersion
  `X → ℙ^N`. Here `X` is smooth of relative dimension `d` and proper over
  `Spec ℂ`.
- `Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement` (module
  `Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement`) says that a
  complex differentiable function on an open subset of `ℂ^d` is analytic there.
- The conclusion is the proposition of
  `Langlands.AbelianScheme.ComplexTorusVarietyStatement`.

The module proves the implication. It does not prove any of the four
propositions.

Complex points carry `rationalSchemeTopology` (a local instance). Projective
space and its complex points are as in
`Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints`, with the atlas
`smoothSchemePointCharts` for `smoothOfRelativeDimension_projectiveSpaceToSpec`.
The torus `ℂ^d / Λ`, its quotient map `proj Λ` and the induced maps `lift Λ f hf`
are those of `Langlands.AbelianScheme.ComplexTorusQuotientManifold`.

## Auxiliary declarations

- `contDiffAt_of_differentiable hC hθ`: under `HolomorphicAnalyticStatement`,
  a complex differentiable `θ : ℂ^d → ℂ^{N+1}` is analytic
  (`ContDiffAt ℂ ω θ z`) at every `z`. Each coordinate `w ↦ θ w k` is complex
  differentiable on `Set.univ`, hence analytic by `hC`, and `contDiffAt_pi`
  combines the coordinates.

Let `Λ` be discrete and let `θ` be analytic at every point, without zeros, with
`hwd : z - w ∈ Λ → projPoint N (θ z) = projPoint N (θ w)`. Write `φ` for
`lift Λ (fun z => projPoint N (θ z)) hwd : Torus Λ → ℙ^N(ℂ)`.

- `contMDiff_lift_projPoint`: `φ` is analytic. Near a point `q` of the torus,
  `φ` agrees with `φ ∘ proj Λ ∘ C`, where `C = chartAt q`: on the chart's source,
  `proj Λ (C q') = q'` (`proj_chartAt`). Now `φ ∘ proj Λ` is
  `z ↦ projPoint N (θ z)`, which is analytic by `contMDiffAt_projPoint_comp`. The
  chart `C` is analytic on its source.
- `injective_mfderiv_lift_projPoint`: if moreover
  `fderiv ℂ θ z v = c • θ z` forces `v = 0`, then every differential of `φ` is
  injective. Write `q = proj Λ y`. The differential of `proj Λ` at `y` is
  invertible because `proj Λ` is a local diffeomorphism
  (`isLocalDiffeomorph_proj` and `IsLocalDiffeomorphAt.isInvertible_mfderiv`).
  So a tangent vector `w` at `q` is the image of some `v`. If the differential
  of `φ` kills `w`, then by the chain rule the differential of
  `z ↦ projPoint N (θ z)` at `y` kills `v`. By
  `exists_fderiv_eq_smul_of_mfderiv_projPoint_comp`,
  `fderiv ℂ θ y v = c • θ y` for some `c`, so `v = 0` and `w = 0`.

## Proof of the main theorem

Let `d`, a discrete full lattice `Λ` and an integral Riemann form be given.

1. `hA` gives `N` and `θ`. By `contDiffAt_of_differentiable hC`, `θ` is
   analytic at every point.
2. If `z - w ∈ Λ`, then `θ w` is a multiple of `θ z`, so
   `projPoint N (θ z) = projPoint N (θ w)` (`projPoint_eq_projPoint_iff`). Hence
   `φ = lift Λ (fun z => projPoint N (θ z)) _` is defined on `Torus Λ`.
3. `φ` is injective. If `φ (proj Λ z) = φ (proj Λ w)`, then `θ w` is a multiple
   of `θ z` (`projPoint_eq_projPoint_iff`), so `z - w ∈ Λ` by `hA`, and
   `proj Λ z = proj Λ w` (`proj_eq_iff`).
4. `Torus Λ` is a compact analytic manifold of dimension `d`
   (`ComplexTorusQuotientManifold`). `φ` is analytic
   (`contMDiff_lift_projPoint`) with injective differentials
   (`injective_mfderiv_lift_projPoint`). `hB` therefore gives a proper scheme
   `X` over `Spec ℂ`, smooth of relative dimension `d`, and an analytic
   diffeomorphism `ψ : Torus Λ ≃ X(ℂ)`. The closed immersion into `ℙ^N` and the
   compatibility `ψ x ≫ i = φ x` are not needed.
5. The uniformization is `u z = ψ (proj Λ z)`:
   - It is a local diffeomorphism, as the composite of the local diffeomorphism
     `proj Λ` (`isLocalDiffeomorph_proj`) and the diffeomorphism `ψ`.
   - It is surjective, because `proj Λ` and `ψ` are.
   - Since `ψ` is injective, `u x = u y ↔ proj Λ x = proj Λ y ↔ x - y ∈ Λ`
     (`proj_eq_iff`).

## Provenance (derived)

The route is the one in J. S. Milne, *Introduction to Shimura Varieties*, in
J. Arthur, D. Ellwood and R. Kottwitz (eds.), *Harmonic Analysis, the Trace
Formula, and Shimura Varieties*, Clay Mathematics Proceedings 4 (2005); literature
ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. Theorem 6.7 (printed
p. 319, PDF p. 331) says that a polarizable complex torus is projective. Its proof
refers to D. Mumford, *Abelian Varieties*, Chapter I, whose Theorem of Lefschetz
(§3) embeds the torus by theta functions. Milne then concludes: "Thus, by
Chow's theorem (3.11), a polarizable complex torus is a projective algebraic
variety". The three hypotheses separate the analytic inputs:

- Lefschetz's embedding, in homogeneous coordinates on `ℂ^d`;
- Chow's theorem, for the image of the torus;
- analyticity of holomorphic functions of several variables, which makes the
  theta embedding analytic in the sense of Mathlib.

The module supplies the rest: the passage from homogeneous coordinates to a map
of the torus into `ℙ^N(ℂ)`, the immersion property, and the assembly of the
uniformization.
