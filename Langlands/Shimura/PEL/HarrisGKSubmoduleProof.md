# Irreducible `(𝔤, K_∞)`-submodules of representations unitary on `|ν| = 1`

Module `Langlands.Shimura.PEL.HarrisGKSubmoduleProof`.

This file proves `HarrisGKSubmoduleStatement D C` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`) as the theorem
`harrisGKSubmodule`: for every `P : RealRepresentation D C` that is unitary on the slice
`|ν| = 1` and has a central character `χ`, there is an irreducible admissible
`(𝔤, K_∞)`-module `M` with an injective linear map `M → P.finitePart.toSubmodule`
intertwining the `K_∞`-actions and the `𝔤`-actions. Notation: `G = G(ℝ)`,
`K_∞ = D.archimedeanCentralizer C`, `𝔤 = D.complexLieAlgebra = ℂ ⊗_ℝ 𝔤₀` with
`𝔤₀ = D.realLieAlgebra`, and the pair `D.archimedeanPair C`.

## Contents

* `HarishChandraPair.isGKModule_restrict`: a subspace `W` of a `(𝔤, K)`-module
  (`HarishChandraPair.IsGKModule`) that is stable under `K` and `𝔤`
  (`PlaceComponent.IsStable`) is a `(𝔤, K)`-module with the restricted actions
  `PlaceComponent.restrictCompact` and `PlaceComponent.restrictLie`. Finiteness of vectors
  is `PlaceComponent.isFiniteVector_restrictCompact`; the continuity and derivative
  conditions for a linear functional `ℓ` on `W` follow from those for an extension of `ℓ`
  to the whole space (`LinearMap.exists_extend`).
* `RealRepresentation.inner_action_action`: for `P` unitary on `|ν| = 1` with central
  character `χ`, every `g ∈ G` satisfies
  `⟪g x, g y⟫ = |χ(z_g)|² ⟪x, y⟫` with `z_g = scalarCentral σ (scale σ g)`, because
  `g = z_g · normalized σ g` (`scalarPoint_mul_normalized`), `z_g` acts by `χ(z_g)` and
  `normalized σ g` lies on the slice.
* `RealRepresentation.exists_inner_lie_add_inner_lie`: for `X ∈ 𝔤₀` there is a constant `c`
  with `⟪π(1 ⊗ X) u, w⟫ + ⟪u, π(1 ⊗ X) w⟫ = c ⟪u, w⟫` for all `K_∞`-finite `u, w`.
  Along `g_t = D.pointsExp C (t • X)`, `⟪g_t u, g_t w⟫ = a(t) ⟪u, w⟫` for a function `a`
  independent of `u, w`. Differentiating at `t = 0` with `P.differentiates` and the product
  rule for inner products gives `⟪u, π w⟫ + ⟪π u, w⟫` on the left; on the right, choose a
  nonzero `K_∞`-finite `u₀` (`RealRepresentation.nontrivial_finitePart`), note
  `a(t) ⟪u, w⟫ = (⟪u, w⟫ / ⟪u₀, u₀⟫) · ⟪g_t u₀, g_t u₀⟫`, and compare derivatives
  (uniqueness of derivatives); this gives `c = d₀ / ⟪u₀, u₀⟫` with `d₀` the derivative at `0`
  of `⟪g_t u₀, g_t u₀⟫`.
* `span_one_tmul_eq_top`: the vectors `1 ⊗ X`, `X ∈ 𝔤₀`, span `ℂ ⊗_ℝ 𝔤₀` over `ℂ`.
* `harrisGKSubmodule : HarrisGKSubmoduleStatement D C`.

## Proof of `harrisGKSubmodule`

Apply `Langlands.Archimedean.exists_isIrreducible_of_quasiUnitary` (module
`Langlands.Representation.Archimedean.QuasiUnitaryIrreducibleSubmodule`) to the
inner-product space `P.finitePart.toSubmodule` with `ρ = P.compactAction` and
`π = P.lie`:

1. every vector is `K_∞`-finite (first condition of `P.isGKModule`);
2. each `k ∈ K_∞` multiplies the inner product by a constant
   (`inner_action_action`);
3. the spanning set `{1 ⊗ X}` (`span_one_tmul_eq_top`) is skew-adjoint up to scalars
   (`exists_inner_lie_add_inner_lie`);
4. pick a nonzero `K_∞`-finite vector `v` (`nontrivial_finitePart`), let `W_v` be the span of
   its `K_∞`-orbit (finite-dimensional), choose a basis `b` of `W_v`, and let `τ(k)` be the
   matrix of `k` on `W_v` in `b` (`LinearMap.toMatrixAlgEquiv`). The entries
   `k ↦ b.coord i (k · b j)` are continuous (continuity of `P.action` on `G × P.Space` and
   of linear maps on finite-dimensional spaces), so `τ` is a continuous matrix
   representation; `T = (W_v ↪ finite vectors) ∘ b.equivFun⁻¹` is a nonzero element of
   `gkIntertwiners P.compactAction d τ`, and this space is finite-dimensional by
   `isAdmissibleGKModule_compactAction` (module
   `Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness`).

This yields an irreducible stable subspace `W` of the `K_∞`-finite vectors. Take `M = W`
with the restricted actions: it is a `(𝔤, K_∞)`-module by `isGKModule_restrict`,
irreducible by `PlaceComponent.isIrreducibleGKModule_restrict`, and admissible by
`IsAdmissibleGKModule.of_injective` applied to the inclusion; the inclusion `W.subtype` is
the required injective intertwiner.

## Origin

For a group connected modulo its centre, that the `K`-finite vectors of an irreducible
unitary representation form an irreducible `(𝔤, K)`-module is part of Wallach, *Real
reductive groups I* (1988), Theorem 3.4.11. The proof here uses topological irreducibility
of `P` only to know that its space is nonzero; otherwise it uses unitarity on `|ν| = 1`, the
central character, admissibility and the differentiation property of `P.lie`, and it
produces an irreducible submodule rather than irreducibility of all `K_∞`-finite vectors
(which can fail when `G` has elements with `ν < 0`).
