import Langlands.Covering.KazhdanPatterson.KPSectionSummandTrace
import Langlands.Covering.KazhdanPatterson.KPArchOperatorMoments

/-! # Adelic spectral moments with one varying local section -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
open HarmonicAnalysis Hecke Analysis Analysis.OperatorIdeals TraceFormula
open TraceFormula.RestrictedTensor TraceFormula.IsotypicTrace
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G B E : Type*} [Group G] [Group B] [Group E]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [LocallyCompactSpace B] [IsTopologicalGroup E] [MeasurableSpace E]
  [BorelSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
  (μ : Measure G) (ν : Measure B) (η : Measure E) [IsHaarMeasure μ] [IsHaarMeasure ν]
  [IsHaarMeasure η] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ y x, ‖ρ y x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun y => ρ y x)
  {F : ℕ → G → ℂ} {c : ℝ} (h : IsScaledPowerFamily μ F c)
  (hs : ∀ (U : OpenSubgroup B) (hU : IsCompact (U : Set B)),
    IsTraceClass (q.levelAction μ ν ρ hn hc U hU h 1))
  {L : Type} [Group L] [TopologicalSpace L] (z : ℂ) (k : ℕ → SchwartzBruhat L → E → ℂ)

omit [Group L] in
include hs in
/-- The finite level here can depend on the test, even for the auxiliary corner
idempotents used to compute the summand traces. -/
theorem sectionOperators (hk : ∀ n a, Continuous (k n a) ∧ HasCompactSupport (k n a) ∧
    ∃ g : HeckeAlgebra ν, ∃ K : OpenSubgroup B, IsCompact (K : Set B) ∧
      (∀ b : K, ∀ y, g (y * b) = g y) ∧ ∀ u b, k n a (q.hom (u,b)) = F (2*n+1) u * g b) :
    HasSectionOperators η ρ z k := by
  intro n a
  obtain ⟨hcont,hsupp,g,K,hK,hg,he⟩ := hk n a
  let T := z • integratedIsometricAction η ρ hn (fun x => (hc x).aestronglyMeasurable) (k n a)
    (hcont.integrable_of_hasCompactSupport hsupp)
  have ht : ∀ w, T w = z • ∫ y, k n a y • ρ y w ∂η := fun _ => rfl
  exact ⟨hcont,hsupp,T,q.integral_traceClass μ ν ρ hn hc K hK h η (hs K hK) z n g hg
    (k n a) hcont he T ht,ht⟩

variable [IsInvInvariant μ] [IsInvInvariant ν] [IsMulRightInvariant η]
  [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
  [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L] (m : Measure L)
  [IsHaarMeasure m] [IsInvInvariant m] {A I X : Type*} [Fintype A]
  {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {Δ : Subgroup N} [DiscreteTopology Δ] {δ : Measure N} [IsHaarMeasure δ] [IsMulRightInvariant δ]

/-- The adelic tests factor at every local input. A shared level and finite
factors independent of the power are required on the family `f`. -/
def HasSectionProducts (f : X → SchwartzBruhat L) : Prop :=
  (∀ n a, Continuous (k n a) ∧ HasCompactSupport (k n a) ∧
    ∃ g : B → ℂ, HasCommonRightLevel (fun _ : Unit => g) ∧ HasCompactSupport g ∧
      ∀ u b, k n a (q.hom (u,b)) = F (2*n+1) u * g b) ∧
  ∃ g : X → B → ℂ, HasCommonRightLevel g ∧ (∀ x, HasCompactSupport (g x)) ∧
    ∀ x n u b, k n (f x) (q.hom (u,b)) = F (2*n+1) u * g x b

include hs in
/-- A common right level on the selected local family and character separation
on the invariant summands give moments in local distribution characters. -/
theorem sectionMoments {j : L →* E} (hj : Continuous j) (he : ∀ n, IsSectionExtension A j (k n))
    (ho : HasSectionOperators η ρ z k)
    (W : I → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hi : ∀ i y v, v ∈ W i → ρ y v ∈ W i)
    (hsep : ∀ i, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (π : Representation ℂ L M),
      IsAdmissible π ∧ π.IsIrreducible ∧ OccurrencesSeparate (restrictAction ρ (W i) (hi i)) j π)
    (f : X → SchwartzBruhat L) (g : X → B → ℂ) (hg : HasCommonRightLevel g)
    (hgc : ∀ x, HasCompactSupport (g x))
    (hprod : ∀ x n a b, k n (f x) (q.hom (a,b)) = F (2*n+1) a * g x b)
    {u : X → ℕ → N → ℂ} (ht : ∀ x n (T : H →L[ℂ] H),
      (∀ w, T w = z • ∫ y, k n (f x) y • ρ y w ∂η) →
      kpTraceOperatorTrace Δ δ (u x n) (operatorTrace T)) :
    ∃ D : I → X → ℂ, (∀ i, IsSectionCharacter m f (D i)) ∧ HasOperatorMoments H Δ δ D u := by
  choose T _ hT using fun x n => (ho n (f x)).2.2
  obtain ⟨D,hD,hC⟩ := section_summand_traces m η ρ hn hc z k hj he ho f T hT W hi hsep
  exact ⟨D,hD,q.operatorMoments μ ν η ρ hn hc h hs W hw hi z g hg hgc
    (fun x n => k n (f x)) (fun x n => (ho n (f x)).1) hprod T hT hC
    (fun x n => ht x n _ (hT x n))⟩

include hs in
/-- Apply both trace-class and character reductions to product tests. -/
theorem sectionMoments_of_products {j : L →* E} (hj : Continuous j) (he : ∀ n, IsSectionExtension A j (k n))
    (W : I → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hi : ∀ i y v, v ∈ W i → ρ y v ∈ W i)
    (hsep : ∀ i, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (π : Representation ℂ L M),
      IsAdmissible π ∧ π.IsIrreducible ∧ OccurrencesSeparate (restrictAction ρ (W i) (hi i)) j π)
    (f : X → SchwartzBruhat L) (hp : q.HasSectionProducts (F := F) k f)
    {u : X → ℕ → N → ℂ} (ht : ∀ x n (T : H →L[ℂ] H),
      (∀ w, T w = z • ∫ y, k n (f x) y • ρ y w ∂η) →
      kpTraceOperatorTrace Δ δ (u x n) (operatorTrace T)) :
    ∃ D : I → X → ℂ, (∀ i, IsSectionCharacter m f (D i)) ∧ HasOperatorMoments H Δ δ D u := by
  have ho : HasSectionOperators η ρ z k := by
    apply q.sectionOperators μ ν η ρ hn hc h hs
    intro n a
    obtain ⟨hcont,hsupp,g,hg,hgc,heq⟩ := hp.1 n a
    obtain ⟨U,hU,hu⟩ := show HasCommonRightLevel (fun _ : Unit => g) from hg
    exact ⟨hcont,hsupp,hg.hecke (fun _ => hgc) ν (),U,hU,hu (),heq⟩
  obtain ⟨g,hg,hgc,hprod⟩ := hp.2
  exact q.sectionMoments μ ν η ρ hn hc h hs z k m hj he ho W hw hi hsep f g hg hgc hprod ht

end Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
