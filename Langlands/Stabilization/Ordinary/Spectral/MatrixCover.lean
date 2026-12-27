import Langlands.Stabilization.Ordinary.Spectral.MatrixSeparation

/-! Localization by families of matrix tests which may vanish on whole classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set MeasureTheory
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.MatrixTests

variable {X Y T : Type*} [MeasurableSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [AddCommGroup T] [Module ℂ T] (D : MatrixTests X T)

def visible : Set X := {x | ∃ f, D.tr x f ≠ 0}

omit [MeasurableSpace X] in
theorem positive_of_visible {x : X} (hx : x ∈ D.visible) : 0 < D.size x := by
  obtain ⟨f,hf⟩ := hx
  by_contra! hn
  have : IsEmpty (Fin (D.size x)) := ⟨fun i => (Nat.not_lt_zero _)
    (lt_of_lt_of_le i.isLt hn)⟩
  exact hf (show Matrix.trace (D.op x f) = 0 by simp [Matrix.trace])

/-- Matrix hypotheses on a part of the support, permitting zero actions elsewhere. -/
structure LocalData (μ : Measure X) (s : Set X) (p : Y → X) : Prop where
  full : ∀ x ∈ s ∩ D.visible, Function.Surjective (D.op x)
  distinct : InjOn (fun x => LinearMap.ker (D.op x)) (s ∩ D.visible)
  adjoints : D.SelfAdjointTraces
  borel : ∀ f, Measurable (fun x => D.tr x f)
  bounded : ∀ f, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖D.tr x f‖ ≤ C
  continuous : ∀ f, Continuous (fun y => D.tr (p y) f)
  sizes : ∃ N : ℕ, ∀ᵐ x ∂μ, D.size x ≤ N

variable {D} {μ : Measure X} {s : Set X} {p : Y → X}

namespace LocalData

variable (H : D.LocalData μ s p) (hs : MeasurableSet s) (hc : s ⊆ range p)

include H in
omit [SecondCountableTopology Y] in
theorem isOpen_preimage : IsOpen (p ⁻¹' D.visible) := by
  have he : p ⁻¹' D.visible = ⋃ f, {y | D.tr (p y) f ≠ 0} := by
    ext y
    simp only [visible, mem_preimage, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact isOpen_iUnion fun f => isOpen_ne_fun (H.continuous f) continuous_const

include H hs hc

theorem measurable : MeasurableSet (s ∩ D.visible) := by
  let O (f : T) := {y | D.tr (p y) f ≠ 0}
  have ho : p ⁻¹' D.visible ⊆ ⋃ f, O f := fun _ h => mem_iUnion.mpr h
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover O
    (fun g => isOpen_ne_fun (H.continuous g) continuous_const) ho
  have he : s ∩ D.visible = s ∩ ⋃ i, {x | D.tr x (f i) ≠ 0} := by
    ext x
    constructor
    · rintro ⟨hx,hv⟩
      obtain ⟨y,rfl⟩ := hc hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hf (show y ∈ p ⁻¹' D.visible from hv))
      exact ⟨hx,mem_iUnion.mpr ⟨i,hi⟩⟩
    · rintro ⟨hx,hv⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv
      exact ⟨hx, f i, hi⟩
  rw [he]
  exact hs.inter (MeasurableSet.iUnion fun i =>
    (H.borel (f i)) (measurableSet_singleton (0 : ℂ)).compl)

theorem carrier : D.Carrier (μ.restrict (s ∩ D.visible)) (s ∩ D.visible) p where
  measurable := H.measurable hs hc
  conull := ae_restrict_mem (H.measurable hs hc)
  cover := fun _ h => hc h.1
  positive := fun _ h => D.positive_of_visible h.2
  full := H.full
  distinct := H.distinct
  adjoints := H.adjoints
  borel := H.borel
  bounded := fun f => (H.bounded f).imp fun _ h => ae_restrict_of_ae h
  continuous := H.continuous

variable [StandardBorelSpace X]

theorem unique (hμ : ∀ᵐ x ∂μ, x ∈ s) {a b : X → ℂ}
    (ha : ∀ f, Integrable (fun x => a x * D.tr x f) μ)
    (hb : ∀ f, Integrable (fun x => b x * D.tr x f) μ)
    (he : ∀ f, ∫ x, a x * D.tr x f ∂μ = ∫ x, b x * D.tr x f ∂μ) :
    ∀ᵐ x ∂μ, x ∈ D.visible → a x = b x := by
  have hm := H.measurable hs hc
  have hi (c : X → ℂ) (f : T) :
      (∫ x in s ∩ D.visible, c x * D.tr x f ∂μ) = ∫ x, c x * D.tr x f ∂μ := by
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    by_cases h : x ∈ D.visible
    · rw [indicator_of_mem (show x ∈ s ∩ D.visible from ⟨hx,h⟩)]
    · have hz : D.tr x f = 0 := Classical.byContradiction fun hn => h ⟨f,hn⟩
      rw [indicator_of_notMem (fun he => h he.2)]
      simp [hz]
  obtain ⟨N,hN⟩ := H.sizes
  have hg : a =ᵐ[μ.restrict (s ∩ D.visible)] b :=
    (H.carrier hs hc).unique (ae_restrict_of_ae hN) (fun f => (ha f).restrict)
      (fun f => (hb f).restrict) (fun f => by rw [hi, hi, he f])
  filter_upwards [hμ, (ae_restrict_iff' hm).mp hg] with x hx hh using fun hv => hh ⟨hx,hv⟩

end LocalData

variable [StandardBorelSpace X]

/-- There is no uniform size bound across the different test families. -/
theorem unique_of_cover {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] (D : ∀ i, MatrixTests X (U i))
    (hs : MeasurableSet s) (hμ : ∀ᵐ x ∂μ, x ∈ s) (hc : s ⊆ range p)
    (H : ∀ i, (D i).LocalData μ s p) (cover : s ⊆ ⋃ i, (D i).visible)
    {a b : X → ℂ}
    (ha : ∀ i f, Integrable (fun x => a x * (D i).tr x f) μ)
    (hb : ∀ i f, Integrable (fun x => b x * (D i).tr x f) μ)
    (he : ∀ i f, ∫ x, a x * (D i).tr x f ∂μ = ∫ x, b x * (D i).tr x f ∂μ) :
    a =ᵐ[μ] b := by
  let O (i : ι) := p ⁻¹' (D i).visible
  have ho : p ⁻¹' s ⊆ ⋃ i, O i := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (show p y ∈ s from hy))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨r,hr,hcov⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover O
    (fun i => (H i).isOpen_preimage) ho
  have hz := (ae_ball_iff hr).mpr fun i _ => (H i).unique hs hc hμ (ha i) (hb i) (he i)
  filter_upwards [hμ,hz] with x hx h
  obtain ⟨y,rfl⟩ := hc hx
  obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (hcov (show y ∈ p ⁻¹' s from hx))
  exact h i hi hv

end Langlands.Stabilization.Ordinary.Spectral.MatrixTests
