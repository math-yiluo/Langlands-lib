import Langlands.Covering.KazhdanPatterson.KPArchAdelicMoments
import Langlands.Covering.KazhdanPatterson.KPArchCommonLevel
import Langlands.Covering.KazhdanPatterson.KPTraceRationalSupport
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # Spectral replacement for traces on automorphic quotients -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped _root_.InnerProductSpace

variable {X I : Type*}

/-- The scalar traces on the full quotient are the moments of one spectral
problem on `H`, with finite expansions in the functions `L i`. -/
def HasOperatorMoments (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [IsHaarMeasure δ] [IsMulRightInvariant δ]
    (L : I → X → ℂ) (f : X → ℕ → N → ℂ) : Prop :=
  ∃ M : X → ℕ → ℂ, HasSpectralMoments H L M ∧ ∀ x j, kpTraceOperatorTrace Δ δ (f x j) (M x j)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {Δ : Subgroup N} [DiscreteTopology Δ] {δ : Measure N} [IsHaarMeasure δ] [IsMulRightInvariant δ]
  {L : I → X → ℂ} {f : X → ℕ → N → ℂ}

/-- A full trace-class operator taking values in the spectral space gives
the same scalar trace after restriction to this space. -/
theorem trace_on_range (V : Submodule ℂ H) [CompleteSpace V] (T : H →L[ℂ] H)
    (ht : IsTraceClass T) (hv : ∀ x, T x ∈ V) :
    operatorTrace T = operatorTrace (summandCompression V T) := by
  have hz : orthogonalCompression Vᗮ T = 0 := by
    ext1 x
    change Vᗮ.orthogonalProjectionOnto (T x.val) = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal]
    exact hv x
  rw [(operatorTrace_orthogonalCompression_add V T ht).2.2,hz,operatorTrace_zero,add_zero]
  rfl

omit [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N] in
theorem trace_on_subspace (V : Submodule ℂ H) [CompleteSpace V] (T : H →L[ℂ] H)
    (ht : IsTraceClass T) (hv : ∀ x, T x ∈ V) (S : V →L[ℂ] V) (hs : ∀ x : V, (S x : H) = T x)
    {k : N → ℂ} (htr : kpTraceOperatorTrace Δ δ k (operatorTrace T)) :
    kpTraceOperatorTrace Δ δ k (operatorTrace S) := by
  have he : summandCompression V T = S := by
    ext1 x
    change V.orthogonalProjectionOnto (T x) = S x
    rw [← hs,V.orthogonalProjectionOnto_mem_subspace_eq_self]
  rwa [trace_on_range V T ht hv,he] at htr

section Comparison
variable {J : Type*} {L' : J → X → ℂ}
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N'] [T2Space N']
  [LocallyCompactSpace N'] [SecondCountableTopology N'] [MeasurableSpace N'] [BorelSpace N']
  {Γ : Subgroup N'} [DiscreteTopology Γ] {δ' : Measure N'} [IsHaarMeasure δ'] [IsMulRightInvariant δ']
  {u : X → ℕ → N' → ℂ}

/-- Comparison for the regular pairs at every moment implies comparison for
the chosen replacement pair at the first moment. -/
theorem HasOperatorMoments.compare (h : HasOperatorMoments H Δ δ L f)
    (h' : HasOperatorMoments H' Γ δ' L' u) {S : Set X} {x : X}
    (hr : FiniteTraceReplacement S x L L') (d : ℂ)
    (he : ∀ y ∈ S, ∀ k t t', kpTraceOperatorTrace Δ δ (f y k) t →
      kpTraceOperatorTrace Γ δ' (u y k) t' → t = d * t') :
    ∃ t t', kpTraceOperatorTrace Δ δ (f x 0) t ∧
      kpTraceOperatorTrace Γ δ' (u x 0) t' ∧ t = d * t' := by
  obtain ⟨M,hm,ht⟩ := h
  obtain ⟨M',hm',ht'⟩ := h'
  exact ⟨_,_,ht x 0,ht' x 0,hm.compare_mul hm' hr d fun y hy k =>
    he y hy k _ _ (ht y k) (ht' y k)⟩
end Comparison

namespace ProductAssembly
variable {G B E : Type*} [Group G] [Group B] [Group E]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [LocallyCompactSpace B] [IsTopologicalGroup E] [MeasurableSpace E]
  [BorelSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
  (μ : Measure G) (ν : Measure B) (η : Measure E) [IsHaarMeasure μ] [IsHaarMeasure ν]
  [IsHaarMeasure η] [IsInvInvariant μ] [IsInvInvariant ν]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ y x, ‖ρ y x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun y => ρ y x)
  {F : ℕ → G → ℂ} {c : ℝ} (h : IsScaledPowerFamily μ F c)

/-- Use common finite right invariance and smoothing at compact open levels
for a family of quotient traces realized by adelic operators. -/
theorem operatorMoments
    (hs : ∀ (U : OpenSubgroup B) (hU : IsCompact (U : Set B)),
      IsTraceClass (q.levelAction μ ν ρ hn hc U hU h 1))
    (W : I → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hρ : ∀ i y v, v ∈ W i → ρ y v ∈ W i) (z : ℂ) (g : X → B → ℂ)
    (hg : HasCommonRightLevel g) (hgc : ∀ x, HasCompactSupport (g x))
    (k : X → ℕ → E → ℂ) (hk : ∀ x j, Continuous (k x j))
    (he : ∀ x j a b, k x j (q.hom (a,b)) = F (2*j+1) a * g x b)
    (T : X → ℕ → H →L[ℂ] H) (hT : ∀ x j v, T x j v = z • ∫ y, k x j y • ρ y v ∂η)
    (hl : ∀ i, ∃ C : ℕ → ℂ, ∀ x j,
      operatorTrace (summandCompression (W i) (T x j)) = L i x * C j)
    (ht : ∀ x j, kpTraceOperatorTrace Δ δ (f x j) (operatorTrace (T x j))) :
    HasOperatorMoments H Δ δ L f := by
  obtain ⟨U,hU,hu⟩ := show HasCommonRightLevel g from hg
  refine ⟨_,?_,ht⟩
  exact q.integralMoments μ ν ρ hn hc U hU h η (hs U hU) W hw hρ z
    (hg.hecke hgc ν) hu k hk he T hT hl

end ProductAssembly
end Langlands.KazhdanPatterson.KPArchRadial
