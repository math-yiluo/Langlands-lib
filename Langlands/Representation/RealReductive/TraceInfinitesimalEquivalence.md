# Traces of infinitesimally equivalent admissible representations

Module: `Langlands.Representation.RealReductive.TraceInfinitesimalEquivalence`, namespace
`Langlands.RealReductive`.

This internal module proves the second assertion of
`Langlands.RealReductive.TraceAdditivityStatement`. Let `R` be a linear real reductive group of
inner type, and `V`, `W` Hilbert representations of `G` with isomorphic Harish-Chandra modules,
`V` admissible. If the integrated operators of `V` and `W` for a test function `f` are trace
class, their traces are equal. The argument follows the proof of Knapp, *Representation Theory
of Semisimple Groups* (1986), Proposition 10.5, printed p. 336. The trace of `π(f)` is the sum
over the `K`-types of the traces of the finite-dimensional compressions of `π(f)` to the
isotypic components. These compressions are built from matrix coefficients of `K`-finite
vectors, which the Harish-Chandra module determines.

Throughout, `K = R.maximalCompact` with its normalized Haar measure `R.maximalCompactHaar`,
and `H` is any subgroup of `G` with any measure `μ`; the statement uses `H = G`.

## Declarations

- `isBlockFamily_proj hfin hcont hadm`: for a representation `ρ` of a compact group `K` on `V`,
  assume every vector is `K`-finite with continuous coefficients, `ρ` is admissible
  (`Archimedean.IsAdmissibleGKModule`), and `ρ` is semisimple. Then the projections
  `KFiniteDual.proj c` onto the isotypic components, indexed by `KFiniteDual.Block ρ`, form a
  block family (`IsBlockFamily`, module `Langlands.Analysis.IsotypicBlockTrace`). Each field is
  a lemma of `Langlands.Representation.KFiniteDual`: `proj_proj_self`, `proj_proj_of_ne`,
  `finiteDimensional_block` (the components are finite-dimensional by admissibility),
  `proj_rho`, `proj_mem_of_mem`, `exists_finset_proj`.
- `hilbertHarishChandraSpace R V`: the Harish-Chandra space of `V.toFrechet`, as a subspace of
  the Hilbert space `V.Space`. `hilbertHarishChandraSpaceEquiv R V` is the identity between the
  two.
- `hasTraceOn_eq_of_linearEquiv R hR μ f V W hVadm ρV dV hV ρW dW hW e hK hL ha hb`: the main
  theorem, for a linear isomorphism `e` of Harish-Chandra modules that intertwines the actions
  of `K` (`hK`) and of `𝔤_ℂ` (`hL`). From `HasTraceOn V.action H μ f a` and
  `HasTraceOn W.action H μ f b` it concludes `a = b`.
- `hasTraceOn_eq_of_isEquivalent`: the same, with the hypothesis
  `(GKModule.ofRepresentation V.toFrechet ρV dV hV).IsEquivalent (GKModule.ofRepresentation W.toFrechet ρW dW hW)`
  as in the statement. Only the admissibility of `V` is used.

## Proof of `hasTraceOn_eq_of_linearEquiv`

Let `TV`, `TW` be the trace-class integrated operators of `V` and `W`.

1. Blocks. The Harish-Chandra module `ρV` is semisimple as a `K`-module
   (`KFiniteDual.isSemisimpleModule`) and admissible
   (`isAdmissibleGKModule_of_submodule_of_isAdmissibleLC`, module
   `ZeroGroupHarishChandraModule`). So its isotypic projections `p_c` form a block family
   (`isBlockFamily_proj`). Their conjugates `e ∘ p_c ∘ e⁻¹`, with the same index set, form a
   block family for `ρW` (`IsBlockFamily.conj`).
2. Trace expansions. The Harish-Chandra spaces are dense (`dense_harishChandraSpace`), and the
   actions of `K` are jointly continuous (`continuous_action_maximalCompact`).
   `exists_hasSum_blockTrace` gives `operatorTrace TV = Σ_c tr(ℓ^V_c ∘ TV)` and
   `operatorTrace TW = Σ_c tr(ℓ^W_c ∘ TW)`, over the blocks `c`.
3. Matching coefficients. Every vector of the Harish-Chandra module of `V` is
   `Z(𝔤_ℂ)`-finite. This is `isEnvelopingCenterFinite_of_admissible` (module
   `AdmissibleCenterFinite`), whose hypothesis that `Ad(K)` fixes the centre comes from inner
   type by `innerTypeEnvelopingCenter`. Let continuous functionals `ψ₁` on `V` and `ψ₂` on `W`
   satisfy `ψ₁(m) = ψ₂(e m)` on the Harish-Chandra space. Since `e` intertwines `K`, also
   `ψ₁(V(k) m) = ψ₂(W(k) e m)` for `k ∈ K`. Part (b) of
   `AnalyticMatrixCoefficientStatement` (proved as `analyticMatrixCoefficient`), applied with
   `X` the whole Harish-Chandra space and `T = e`, extends this to
   `ψ₁(V(x) m) = ψ₂(W(x) e m)` for all `x ∈ G`. Integrating against `f` gives
   `ψ₁(TV m) = ψ₂(TW (e m))`.
4. Equal blocks. By step 3, `trace_block_eq` applies to each pair of blocks, so
   `tr(ℓ^V_c ∘ TV) = tr(ℓ^W_c ∘ TW)` for every `c`. The two sums have the same terms, so
   `a = b` by uniqueness of sums (`HasSum.unique`).
