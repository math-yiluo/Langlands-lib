import Langlands.Covering.KazhdanPatterson.KPSectionAdelicMoments
import Langlands.Covering.KazhdanPatterson.KPSectionDiscreteSpectrum
import Langlands.TraceFormula.IsotypicTrace.OccurrenceClosure

/-! # Spectral moments on a closed invariant subspace -/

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
  {L : Type} [Group L] [TopologicalSpace L] {X : Type*}
  (k : ℕ → SchwartzBruhat L → E → ℂ) (f : X → SchwartzBruhat L)

variable (D : Submodule ℂ H) [CompleteSpace D] (hd : ∀ y, ∀ x ∈ D, ρ y x ∈ D)
local notation "R" => restrictAction ρ D hd
local notation "sn" => (fun y (x : D) => hn y x.val)
local notation "sc" => (fun (x : D) => (hc x.val).subtype_mk (fun y => hd y x.val x.property))

/-- Hilbert–Schmidt smoothing at the initial power on the indicated subspace. -/
def HasLevelSmoothing : Prop :=
  ∀ (U : OpenSubgroup B) (hU : IsCompact (U : Set B)),
    IsHilbertSchmidt (q.levelAction μ ν R sn sc U hU h 0)

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [IsHaarMeasure δ] [IsMulRightInvariant δ]
  (z : ℂ) (u : X → ℕ → N → ℂ)

/-- Realization on the ambient space with range in `D` and quotient traces. -/
def HasSectionTrace : Prop :=
  ∀ x n, ∃ T : H →L[ℂ] H, (∀ w, T w = z • ∫ y, k n (f x) y • ρ y w ∂η) ∧
    IsTraceClass T ∧ (∀ w, T w ∈ D) ∧ kpTraceOperatorTrace Δ δ (u x n) (operatorTrace T)

variable {q μ ν η ρ k f D Δ δ z u}

omit [Group L] [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] in
include hn hc in
theorem HasSectionTrace.restrict (ht : HasSectionTrace η ρ k f D Δ δ z u)
    (hk : ∀ x n, Continuous (k n (f x)) ∧ HasCompactSupport (k n (f x)))
    (x : X) (n : ℕ) (S : D →L[ℂ] D)
    (hs : ∀ w, S w = z • ∫ y, k n (f x) y • R y w ∂η) :
    kpTraceOperatorTrace Δ δ (u x n) (operatorTrace S) := by
  obtain ⟨T,hT,hclass,hr,htr⟩ := ht x n
  apply trace_on_subspace D T hclass hr S _ htr
  intro w
  have hi := isometricActionIntegrand_integrable η R sn (fun v => (sc v).aestronglyMeasurable)
    (k n (f x)) ((hk x n).1.integrable_of_hasCompactSupport (hk x n).2) w
  change D.subtypeL (S w) = T w
  rw [hs,hT,map_smul,← D.subtypeL.integral_comp_comm hi]
  rfl

variable [IsInvInvariant μ] [IsInvInvariant ν] [IsMulRightInvariant η]
  [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
  [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L] (m : Measure L)
  [IsHaarMeasure m] [IsInvInvariant m] {A I : Type*} [Fintype A] {j : L →* E}

/-- Local occurrences of one irreducible admissible model separate operators
on the entire summand. -/
def HasSectionModel (ρ : E →* (H →L[ℂ] H)) (j : L →* E) (W : Submodule ℂ H) (hw : ∀ y, ∀ v ∈ W, ρ y v ∈ W) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (π : Representation ℂ L M),
    IsAdmissible π ∧ π.IsIrreducible ∧ OccurrencesSeparate (restrictAction ρ W hw) j π

/-- Pass from ambient trace identities and local models to the moment
expansion on the invariant subspace. -/
theorem restrictedSectionMoments (hp : q.HasSectionProducts (F := F) k f)
    (hl : q.HasLevelSmoothing μ ν ρ hn hc h D hd)
    (ht : HasSectionTrace η ρ k f D Δ δ z u)
    (hj : Continuous j) (he : ∀ n, IsSectionExtension A j (k n))
    (W : I → Submodule ℂ H) [∀ i, CompleteSpace ((W i).comap D.subtype)]
    (hw : IsHilbertSum ℂ (fun i => (W i).comap D.subtype)
      (fun i => ((W i).comap D.subtype).subtypeₗᵢ))
    (hW : ∀ i, W i ≤ D) (hi : ∀ i y v, v ∈ W i → ρ y v ∈ W i)
    (hsep : ∀ i, HasSectionModel ρ j (W i) (hi i)) :
    ∃ P : I → X → ℂ, (∀ i, IsSectionCharacter m f (P i)) ∧ HasOperatorMoments D Δ δ P u := by
  have hs := fun U hU => q.levelAction_traceClass μ ν R sn sc U hU h (hl U hU)
  have hR : ∀ i y, ∀ w ∈ (W i).comap D.subtype, R y w ∈ (W i).comap D.subtype :=
    fun i y w h' => hi i y w.val h'
  refine q.sectionMoments_of_products μ ν η R sn sc h hs z k m hj he _ hw hR ?_ f hp
    (ht.restrict hn hc hd (fun x n => ⟨(hp.1 n (f x)).1,(hp.1 n (f x)).2.1⟩))
  intro i
  obtain ⟨M,hM,hM',π,ha,hir,hocc⟩ := hsep i
  refine ⟨M,hM,hM',π,ha,hir,occurrences_comap D (W i) (restrictAction ρ (W i) (hi i))
    (restrictAction R _ (hR i)) j π (hW i) hocc ?_⟩
  intro y x x' hx
  exact congrArg (ρ (j y)) hx

/-- If a smoothing space contains all the operator images, its discrete
summands suffice. We assume smoothing also on each closed invariant subspace
of that space and local separation on its irreducible subrepresentations. -/
theorem discreteSectionMoments (hp : q.HasSectionProducts (F := F) k f)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) (hi : ∀ y, ∀ v ∈ M, ρ y v ∈ M)
    (hl : ∀ (V : Submodule ℂ H) [CompleteSpace V], V ≤ M →
      ∀ hv : ∀ y, ∀ v ∈ V, ρ y v ∈ V, q.HasLevelSmoothing μ ν ρ hn hc h V hv)
    (ht : HasSectionTrace η ρ k f M Δ δ z u)
    (hj : Continuous j) (he : ∀ n, IsSectionExtension A j (k n))
    (hsep : ∀ (W : Submodule ℂ H), W ≤ M →
      ∀ hw : IsIrreducibleSubrepresentation (IsotypicTrace.toRepresentation ρ) W,
        HasSectionModel ρ j W hw.2.2.1) :
    ∃ (V : Submodule ℂ H) (_ : CompleteSpace V) (S : Set (Submodule ℂ H)) (P : S → X → ℂ),
      (∀ i, IsSectionCharacter m f (P i)) ∧ HasOperatorMoments V Δ δ P u := by
  obtain ⟨S,hS⟩ := exists_sectionSpectrum (IsotypicTrace.toRepresentation ρ) hn M hM hi
  let V := (sSup S).topologicalClosure
  have hV : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hle : ∀ i : S, i.val ≤ V := fun i => (le_sSup i.property).trans
    (Submodule.le_topologicalClosure _)
  have hsub : ∀ i : S, CompleteSpace (i.val.comap V.subtype) := fun i =>
    ((hS.1 _ i.property).1.preimage (continuous_subtype_val (p := (· ∈ V)))).completeSpace_coe
  have htr : HasSectionTrace η ρ k f V Δ δ z u := by
    intro x n
    obtain ⟨T,hT,hclass,hr,htr⟩ := ht x n
    refine ⟨T,hT,hclass,hS.integral hn hclass hr η (fun y => z * k n (f x) y) id ?_,htr⟩
    intro w
    rw [hT,← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (mul_smul z _ _).symm)
  refine ⟨V,hV,S,restrictedSectionMoments hn hc h (hS.invariant hn) m hp
    (hl V hS.2.2.1 (hS.invariant hn)) htr hj he (fun i : S => i.val) hS.hilbertSum hle
    (fun i => (hS.1 _ i.property).2.2.1) ?_⟩
  exact fun i => hsep _ ((hle i).trans hS.2.2.1) (hS.1 _ i.property)

end Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
