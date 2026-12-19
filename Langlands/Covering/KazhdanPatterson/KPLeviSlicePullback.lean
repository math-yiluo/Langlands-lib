import Langlands.Covering.KazhdanPatterson.KPLeviAutomorphicMeasure

/-! # Pullback of discrete slices to the product of the block quotients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Function Langlands.Analysis Global
open scoped _root_.InnerProductSpace

section Slices
variable {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {G : Fin k → Type} [∀ i, Group (G i)]

/-- The discrete slice property for an actual function, allowing arbitrary representatives. -/
def HasDiscreteSliceRepresentative (ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i)))
    (f : (∀ i, X i) → ℂ) : Prop :=
  ∀ i, ∀ᵐ x ∂Measure.pi μ, ∃ w ∈ discretePart (ρ i), (fun t => f (update x i t)) =ᵐ[μ i] ⇑w

variable [∀ i, SigmaFinite (μ i)]

theorem ae_update_of_ae_pi {p : (∀ i, X i) → Prop} (h : ∀ᵐ x ∂Measure.pi μ, p x) (i : Fin k) :
    ∀ᵐ x ∂Measure.pi μ, ∀ᵐ t ∂μ i, p (update x i t) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have e := measurePreserving_piFinSuccAbove μ i
    have ha := (e.symm.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae h
    have hb := Measure.ae_ae_of_ae_prod ha
    have hc := (Measure.quasiMeasurePreserving_snd.comp e.quasiMeasurePreserving).ae hb
    change ∀ᵐ x ∂Measure.pi μ, ∀ᵐ t ∂μ i, p (i.insertNth t (i.removeNth x)) at hc
    simpa only [Fin.insertNth_removeNth] using hc

theorem HasDiscreteSliceRepresentative.toLp {ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i))}
    {f : (∀ i, X i) → ℂ} (h : HasDiscreteSliceRepresentative ρ f)
    {v : Lp ℂ 2 (Measure.pi μ)} (hv : ⇑v =ᵐ[Measure.pi μ] f) : HasDiscreteBlockSlices ρ v := by
  intro i
  filter_upwards [h i, ae_update_of_ae_pi hv i] with x hx he
  obtain ⟨w,hw,hw'⟩ := hx
  exact ⟨w,hw,Filter.EventuallyEq.trans he hw'⟩
end Slices

section Quotient
variable {M : Type} [Group M] {Δ : Subgroup M} [MeasurableSpace (LeftCosetSpace Δ)]

theorem blockQuotientL2Action_inner (E : BlockQuotientMeasure Δ) (m : M) (x y : Lp ℂ 2 E.ν) :
    ⟪blockQuotientL2Action E.ν E.hν m x, blockQuotientL2Action E.ν E.hν m y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (E.hν m)).inner_map_map x y

variable {k : ℕ} {G : Fin k → Type} [∀ i, Group (G i)] {Γ : ∀ i, Subgroup (G i)}
  [∀ i, MeasurableSpace (LeftCosetSpace (Γ i))] (D : ∀ i, BlockQuotientMeasure (Γ i))
  (E : BlockQuotientMeasure Δ) {q : (∀ i, LeftCosetSpace (Γ i)) → LeftCosetSpace Δ}

/-- Pullback along an equivariant quotient map intertwines the corresponding actions. -/
theorem blockQuotientL2Action_pullback (hq : MeasurePreserving q (Measure.pi fun i => (D i).ν) E.ν)
    (m : M) (g : ∀ i, G i) (he : ∀ x, q (fun i => LeftCosetSpace.rightTranslate (Γ i) (g i) (x i)) =
      LeftCosetSpace.rightTranslate Δ m (q x)) (v : Lp ℂ 2 E.ν) :
    Lp.compMeasurePreserving q hq (blockQuotientL2Action E.ν E.hν m v) =
      BlockQuotientMeasure.translate D g (Lp.compMeasurePreserving q hq v) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  have ht := measurePreserving_pi _ _ (fun i => (D i).hν (g i))
  change Lp.compMeasurePreserving q hq (Lp.compMeasurePreserving _ (E.hν m) v) =
    Lp.compMeasurePreserving _ ht (Lp.compMeasurePreserving q hq v)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  have heq {f f' : (∀ i, LeftCosetSpace (Γ i)) → LeftCosetSpace Δ}
      (hf : MeasurePreserving f (Measure.pi fun i => (D i).ν) E.ν)
      (hf' : MeasurePreserving f' (Measure.pi fun i => (D i).ν) E.ν) (e : f = f') :
      Lp.compMeasurePreserving f hf v = Lp.compMeasurePreserving f' hf' v := by subst f'; rfl
  exact heq _ _ (funext he).symm
end Quotient

namespace KPTraceCoverData
open GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic PowerAdaptedSection
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "Γ" => C.coveredBlockAutomorphicSubgroup B
local notation "j" => fun i => ((G) i).subtype
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

/-- A nonzero automorphic vector with discrete slices supplies the block slice model. -/
theorem hasBlockSliceModel_of_quotient :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : ∀ i, MeasurableSpace ((G) i) := fun _ => borel _
    letI : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
    letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
    ∀ (s : ∀ i, PowerAdaptedSection ((Γ) i) ((N) i)) (D : ∀ i, BlockQuotientMeasure ((Γ) i))
      (E : BlockQuotientMeasure Λ), MeasurePreserving (quotientProduct s j Λ)
        (Measure.pi fun i => (D i).ν) E.ν →
    ∀ Z : Submodule ℂ (Lp ℂ 2 E.ν), (∀ m v, v ∈ Z → blockQuotientL2Action E.ν E.hν m v ∈ Z) →
    ∀ z ∈ Z, z ≠ 0 → ∀ φ : LeftCosetSpace Λ → ℂ, ⇑z =ᵐ[E.ν] φ →
      HasDiscreteSliceRepresentative (fun i => blockQuotientL2Action (D i).ν (D i).hν)
        (φ ∘ quotientProduct s j Λ) → C.HasBlockSliceModel B (blockQuotientL2Action E.ν E.hν) Z := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace ((G) i) := fun _ => borel _
  let : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  intro s D E hq Z hZ z hz hn φ hφ hs
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  let J : Lp ℂ 2 E.ν →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ hq
  refine ⟨hZ,D,J.toContinuousLinearMap.comp Z.subtypeL, ?_, ⟨z,hz⟩, ?_, ?_⟩
  · intro p v
    exact blockQuotientL2Action_pullback D E hq _ _ (C.leviQuotientProduct_translate B s p) v.val
  · exact hs.toLp ((Lp.coeFn_compMeasurePreserving z hq).trans (hq.quasiMeasurePreserving.ae_eq_comp hφ))
  · change J z ≠ 0
    exact fun h => hn (J.injective (h.trans (map_zero J).symm))

end KPTraceCoverData
end Langlands.KazhdanPatterson
