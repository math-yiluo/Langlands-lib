import Langlands.Covering.KazhdanPatterson.KPTraceLinearBox
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestBlock
import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers

/-! # The projected integral box in coordinates of the cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory KPArchRadial
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "V" => KTheory.NumberFieldPlace K
local notation "S" => kpArchimedeanPlaces K
local notation "B" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "Y" => ∀ i : ↥S, (B) i.val
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "I" => fun i : V => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings i)
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

/-- Projection of the whole infinite block to the matrix group at infinity. -/
def kpBlockInfinite (y : Y) : InfiniteAdelicGL K r :=
  (infiniteCoordinates K r).symm fun w => (y ⟨.inr w,w,rfl⟩).right

private theorem eval_project (x : D.cocycle.Extension) (i : V) :
    kpAdelicGLEval r i ((π₀) x) = x.right i := by
  rw [kpNumberFieldAdelicProjection_apply,kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]

private theorem mem_box_iff (W : Set (InfiniteAdelicGL K r)) (x : D.cocycle.Extension) :
    (π₀) x ∈ kpTraceLinearBox W ↔ AdelicGL.infinite K r ((π₀) x) ∈ W ∧
      ∀ i ∉ S, x.right i ∈ (I) i := by
  apply and_congr Iff.rfl
  constructor
  · rintro h (i|i) hi
    · rw [← D.eval_project]
      exact h i
    exact (hi ⟨i,rfl⟩).elim
  intro h i
  rw [D.eval_project]
  exact h (.inl i) (by rintro ⟨w,h⟩; cases h)

variable [∀ i : KTheory.NumberFieldPlace K, TopologicalSpace (D.localCocycle i).Extension]
  [Fintype ↥(kpArchimedeanPlaces K)] {m : ℕ} {v : Fin m ↪ KTheory.NumberFieldPlace K}
  {G : Fin m → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  (e : ∀ p, G p ≃ₜ* (D.localCocycle (v p)).Extension)
local notation "Z" => KPBlockTail D.liftedLevel v S
local notation "E" => D.kpTestBlock S e
local notation "U" => fun p => {g : G p | (e p g).right ∈ (I) (v p)}

variable (hd : ∀ p, v p ∉ kpArchimedeanPlaces K)
  (ht : ∀ i ∉ Set.range v ∪ kpArchimedeanPlaces K, i ∈ kpNumberFieldTamePlaces (K := K) n)

include hd ht in
theorem kpBlockBox_subset (W : Set (InfiniteAdelicGL K r)) :
    (π₀) ⁻¹' kpTraceLinearBox W ⊆ ((E).range : Set _) := by
  rw [D.kpTestBlock_range]
  intro x hx
  rw [SetLike.mem_coe,D.mem_kpBlockCover_range_iff hd
    ((Set.range_nonempty Sum.inr).mono Set.subset_union_right)]
  intro i hi
  rw [adelicTameLinearLevel,ite_eq_left (ht i hi)]
  exact ((D.mem_box_iff W x).mp hx).2 i (fun h => hi (Or.inr h))

include hd ht in
theorem kpBlockBox_preimage (W : Set (InfiniteAdelicGL K r)) :
    (E) ⁻¹' ((π₀) ⁻¹' kpTraceLinearBox W) =
      Set.univ.pi (U) ×ˢ ((D.kpBlockInfinite ⁻¹' W) ×ˢ (Set.univ : Set Z)) := by
  ext ⟨x,y,z⟩
  let a : KPBlockDomain D.liftedLevel v S := ((fun p => e p (x p)),y,z)
  let b := kpBlockMap D.liftedLevel v S a
  let t := (E) (x,y,z)
  have h (i : V) : t.right i = (b i).right := rfl
  have hArch : AdelicGL.infinite K r ((π₀) t) = D.kpBlockInfinite y := by
    apply (infiniteCoordinates K r).injective
    rw [kpBlockInfinite,ContinuousMulEquiv.apply_symm_apply]
    funext w
    change kpAdelicGLEval r (.inr w) ((π₀) t) = _
    rw [D.eval_project,h]
    exact congrArg (fun s => s.right) (kpBlockMap.second D.liftedLevel hd a ⟨.inr w,w,rfl⟩)
  change (π₀) t ∈ kpTraceLinearBox W ↔ (∀ p ∈ Set.univ, x p ∈ (U) p) ∧ D.kpBlockInfinite y ∈ W ∧ True
  rw [D.mem_box_iff,hArch]
  constructor
  · rintro ⟨hw,hx⟩
    refine ⟨fun p _ => ?_,hw,trivial⟩
    have hi := hx (v p) (hd p)
    rw [h] at hi
    unfold b at hi
    rw [kpBlockMap.selected] at hi
    exact hi
  rintro ⟨hx,hw,_⟩
  refine ⟨hw,fun i hi => ?_⟩
  rw [h]
  by_cases hp : i ∈ Set.range v
  · obtain ⟨p,rfl⟩ := hp
    unfold b
    rw [kpBlockMap.selected]
    exact hx p (Set.mem_univ _)
  have hi' : i ∉ Set.range v ∪ S := fun h => h.elim hp hi
  have hk := ((D.mem_liftedLevel_iff i _).mp (kpBlockMap.mem_box D.liftedLevel a ⟨i,hi'⟩)).2
  rw [adelicTameLinearLevel,ite_eq_left (ht i hi')] at hk
  exact hk

/-- The mass of the projected integral box is the product of the selected
integral volumes and the projected archimedean volume. -/
def KPTraceCoverBoxStatement : Prop :=
  (∀ p, v p ∉ S) → (∀ i ∉ Set.range v ∪ S, i ∈ tame) →
  ∀ [MeasurableSpace D.cocycle.Extension] [MeasurableSpace (Y)] [MeasurableSpace Z]
    [∀ p, MeasurableSpace (G p)] (μ : ∀ p, Measure (G p)) [∀ p, SigmaFinite (μ p)]
    (γ : Measure (Y)) [SigmaFinite γ] (δ : Measure Z) [IsProbabilityMeasure δ]
    (η : Measure D.cocycle.Extension), Measurable (E) →
    η.restrict ((E).range : Set _) = ((Measure.pi μ).prod (γ.prod δ)).map (E) →
    ∀ W : Set (InfiniteAdelicGL K r), MeasurableSet ((π₀) ⁻¹' kpTraceLinearBox W) →
    η ((π₀) ⁻¹' kpTraceLinearBox W) = (∏ p, μ p ((U) p)) * γ (D.kpBlockInfinite ⁻¹' W)

set_option synthInstance.maxHeartbeats 500000 in
theorem kpTraceCoverBox : D.KPTraceCoverBoxStatement e := by
  intro hd ht _ _ _ _ μ _ γ _ δ _ η hm hη W hw
  rw [← Measure.restrict_eq_self _ (D.kpBlockBox_subset e hd ht W), hη, Measure.map_apply hm hw,
    D.kpBlockBox_preimage e hd ht, Measure.prod_prod, Measure.pi_pi, Measure.prod_prod,
    measure_univ,mul_one]

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
