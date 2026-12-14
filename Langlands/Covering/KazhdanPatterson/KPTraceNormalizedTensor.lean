import Langlands.Covering.KazhdanPatterson.KPTraceTensorSupport

/-! # Exact tensor identities for normalized split averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter _root_.Topology
open scoped Classical RestrictedProduct

section
variable {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P] [TopologicalSpace P]
  [MeasurableSpace P] [Group M] [TopologicalSpace M] (e : Y ≃ₜ* P × M) (α : Measure P)

/-- Split average of a test divided by its uniform product constant. -/
def kpTraceNormalizedSplit (c : ℂ) (k : Y → ℂ) : M → ℂ :=
  kpTraceSplitAverage e α (fun y => c⁻¹ * k y)

theorem kpTraceNormalizedSplit_average [MeasurableSpace (Subgroup.center M)]
    (ν : Measure (Subgroup.center M)) (ω : Subgroup.center M →* ℂˣ) {c : ℂ} (hc : c ≠ 0)
    {k : Y → ℂ} {g : M} {b : ℂ} (h : centerAverage ν ω (kpTraceSplitAverage e α k) g = b * c) :
    centerAverage ν ω (kpTraceNormalizedSplit e α c k) g = b := by
  have he (m : M) : kpTraceNormalizedSplit e α c k m = c⁻¹ * kpTraceSplitAverage e α k m :=
    integral_const_mul _ _
  calc
    _ = c⁻¹ * centerAverage ν ω (kpTraceSplitAverage e α k) g := by
      rw [centerAverage,centerAverage,← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [he, mul_assoc]
    _ = _ := by rw [h, mul_comm b, inv_mul_cancel_left₀ hc]

theorem kpTraceNormalizedSplit_test [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [BorelSpace P] [α.IsHaarMeasure] (c : ℂ)
    {k : Y → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    Continuous (kpTraceNormalizedSplit e α c k) ∧ HasCompactSupport (kpTraceNormalizedSplit e α c k) := by
  have hC := hK.isCompact.image e.continuous
  have hz (p : P) (m : M) (h : (p,m) ∉ e '' tsupport k) : c⁻¹ * k (e.symm (p,m)) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (show e.symm (p,m) ∉ tsupport k from
      fun hi => h ⟨_,hi,e.apply_symm_apply _⟩), mul_zero]
  constructor
  · apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (f := fun m p => c⁻¹ * k (e.symm (p,m)))
      (μ := α) (hC.image continuous_fst)
    · exact (continuous_const.mul (hk.comp (e.symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)))).continuousOn
    · exact fun m p _ h => hz p m fun hi => h ⟨_,hi,rfl⟩
  · apply HasCompactSupport.intro (hC.image continuous_snd)
    intro m hm
    change (∫ p, c⁻¹ * k (e.symm (p,m)) ∂α) = 0
    simp only [show ∀ p, c⁻¹ * k (e.symm (p,m)) = 0 from fun p => hz p m fun hi => hm ⟨_,hi,rfl⟩,
      integral_zero]

end

namespace kpTraceCentreCoordinates
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  (q : (Πʳ i, [G i, K i]) ≃ₜ* H)

local notation "Z" => fun i => Subgroup.center (G i)
variable {P M : Type*} [CommGroup P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] (e : H ≃ₜ* P × M)
  [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, MeasurableSpace (Subgroup.center (G i))] [∀ i, BorelSpace (Subgroup.center (G i))]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [IsTopologicalGroup P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [IsTopologicalGroup M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (Subgroup.center M)]
  [BorelSpace (Subgroup.center M)] [MeasurableSpace (Subgroup.center H)]
  [BorelSpace (Subgroup.center H)]
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]

local notation "χₗ" => restriction q.toMonoidHom (linear_centre q) e

set_option maxHeartbeats 800000 in
theorem exists_kpTrace_normalized_linear_tensor
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
    ∃ (m : ∀ i, Measure (Z i)) (c : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ f : ∀ i, G i → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
      (∀ᶠ i in cofinite, ∀ g, f i g = if g ∈ K i then 1 else 0) →
      Continuous (linearTensor q f) ∧ HasCompactSupport (linearTensor q f) ∧
      (∀ᶠ i in cofinite, centerAverage (m i) (χₗ ω i) (f i) 1 = 1) ∧
      ∀ x : Πʳ i, [G i, K i],
        centerAverage ν ω (kpTraceNormalizedSplit e α c (linearTensor q f)) (e (q x)).2 =
          ∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i) := by
  obtain ⟨m,c,hm,hc,h⟩ := exists_kpTrace_linear_tensor q e α ν hK
  refine ⟨m,c,hm,hc,fun ω hω f hf hfK ht => ?_⟩
  obtain ⟨hcont,hcomp,hp⟩ := h ω hω f hf hfK ht
  refine ⟨hcont,hcomp,?_,fun x => kpTraceNormalizedSplit_average e α ν ω hc (hp x)⟩
  refine linearTensor_support q (kpTraceSplitFunctional e α ν ω)
    (kpTraceSplitFunctional_zero e α ν ω) (fun i g => centerAverage (m i) (χₗ ω i) g 1)
    hc ?_ f hf hfK ht
  intro g hg hgK hgT
  simpa only [kpTraceSplitFunctional,map_one,Prod.snd_one,RestrictedProduct.one_apply] using
    (h ω hω g hg hgK hgT).2.2 1

end kpTraceCentreCoordinates

namespace RestrictedProductCocycleData
open kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
variable {ι : Type*} [Nonempty ι] {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A)

local notation "E" => D.cocycle.Extension
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "Z" => fun i => Subgroup.center (L i)
variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable [Finite A] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)]
  [∀ i, T2Space (D.localCocycle i).Extension]
  [∀ i, SecondCountableTopology (D.localCocycle i).Extension]
  [∀ i, LocallyCompactSpace (D.localCocycle i).Extension]
  [∀ i, MeasurableSpace (Subgroup.center (D.localCocycle i).Extension)]
  [∀ i, BorelSpace (Subgroup.center (D.localCocycle i).Extension)]
  [T2Space D.cocycle.Extension] [SecondCountableTopology D.cocycle.Extension]
  [LocallyCompactSpace D.cocycle.Extension]
  [MeasurableSpace (Subgroup.center D.cocycle.Extension)] [BorelSpace (Subgroup.center D.cocycle.Extension)]
  {P M : Type*} [CommGroup P] [TopologicalSpace P] [IsTopologicalGroup P]
  [SecondCountableTopology P] [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
  (e : D.cocycle.Extension ≃ₜ* P × M)
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]

local notation "χₗ" => restriction D.coverMap D.coverMap_mem_center_iff e

include hOpen in
set_option maxHeartbeats 1000000 in
theorem exists_kpTrace_normalized_cover_tensor
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
    ∃ (m : ∀ i, Measure (Z i)) (c : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ (χ : A →* ℂˣ), (∀ a, χ a * ω (kpTraceCentreSnd e (D.kpTraceCoefficient a)) = 1) →
      ∀ f : ∀ i, L i → ℂ, D.IsGenuineLocalFactors χ f → (∀ i, Continuous (f i)) →
      (∀ i, HasCompactSupport (f i)) → (∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → g.right ∈ K i) →
      Continuous (D.restrictedTensor f) ∧ HasCompactSupport (D.restrictedTensor f) ∧
      (∀ᶠ i in cofinite, centerAverage (m i) (χₗ ω i) (f i) 1 = 1) ∧
      ∀ x : D.RestrictedLocalCovers,
        centerAverage ν ω (kpTraceNormalizedSplit e α c (D.restrictedTensor f)) (e (D.coverMap x)).2 =
          ∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i) := by
  obtain ⟨m,c,hm,hc,h⟩ := D.exists_kpTrace_cover_tensor hOpen e α ν hπ hK
  refine ⟨m,c,hm,hc,fun ω hω χ hχ f hf hf' hfK ht => ?_⟩
  obtain ⟨hcont,hcomp,hp⟩ := h ω hω χ hχ f hf hf' hfK ht
  refine ⟨hcont,hcomp,?_,fun x => kpTraceNormalizedSplit_average e α ν ω hc (hp x)⟩
  refine D.restrictedTensor_support χ (kpTraceSplitFunctional e α ν ω)
    (kpTraceSplitFunctional_zero e α ν ω) (fun i g => centerAverage (m i) (χₗ ω i) g 1)
    hc ?_ f hf hf' hfK ht
  intro g hg hg' hgK hgT
  simpa only [kpTraceSplitFunctional,map_one,Prod.snd_one,RestrictedProduct.one_apply] using
    (h ω hω χ hχ g hg hg' hgK hgT).2.2 1

end RestrictedProductCocycleData
end Langlands.KazhdanPatterson
