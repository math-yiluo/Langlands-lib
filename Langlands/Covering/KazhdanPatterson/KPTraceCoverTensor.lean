import Langlands.Covering.KazhdanPatterson.KPTraceProjectedProduct
import Langlands.Covering.KazhdanPatterson.KPPlaceSetRestrictedTensor
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # Central averages of restricted tensors on a finite cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open Filter Function _root_.MeasureTheory _root_.Topology kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection projection_surjective range_inl_eq_ker_projection
  inl inl_mul_sectionMap sectionMap)
open scoped RestrictedProduct Classical

attribute [local instance] trivialCoefficientAction

private theorem proper_projection {Y A : Type*} [Group Y] [CommGroup A] [Finite A]
    (σ : CentralTwoCocycle Y A) [TopologicalSpace Y] [TopologicalSpace σ.Extension]
    [IsTopologicalGroup σ.Extension] (hp : IsLocalHomeomorph (projection σ)) :
    IsProperMap (projection σ) := by
  apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap (projection_surjective σ)
  rw [← range_inl_eq_ker_projection]
  exact Set.finite_range _

variable {ι : Type*} [Nonempty ι] {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A)

local notation "E" => D.cocycle.Extension
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "Z" => fun i => Subgroup.center (L i)
local notation "j" => single D.coverMap D.coverMap_mem_center_iff

/-- Coefficients viewed as elements of the global centre. -/
def kpTraceCoefficient : A →* Subgroup.center E :=
  (inl D.cocycle).codRestrict _ D.cocycle.inl_mem_center

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hOpen in
/-- Outside a finite set the weighted central translate of the test on the lifted level
is precisely the indicator of the underlying level. -/
theorem kpTrace_tensor_tail (ψ : Subgroup.center E →* ℂˣ) (hψ : Continuous ψ)
    {χ : A →* ℂˣ} (hc : ∀ a, χ a * ψ (D.kpTraceCoefficient a) = 1)
    {f : ∀ i, L i → ℂ} (hf : D.IsGenuineLocalFactors χ f)
    (ht : ∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → g.right ∈ K i) :
    ∀ᶠ i in cofinite, ∀ g ∈ D.liftedLevel i, ∀ z : Z i,
      f i (z.val * g) * (ψ (j i z) : ℂ) = if z.val.right ∈ K i then 1 else 0 := by
  have hq := (D.coverMap_isOpenQuotientMap hOpen).continuous
  filter_upwards [single_tail D.coverMap D.coverMap_mem_center_iff hq ψ hψ,
    hf.eventually_eq_one, ht] with i hi hu hs
  intro g hg z
  by_cases hz : z.val.right ∈ K i
  · rw [ite_eq_left hz]
    let a := z.val.left
    let c : Z i := ⟨inl (D.localCocycle i) a, (D.localCocycle i).inl_mem_center a⟩
    let u := c⁻¹ * z
    have he : u.val = sectionMap (D.localCocycle i) z.val.right := by
      change (inl (D.localCocycle i) z.val.left)⁻¹ * z.val = _
      exact inv_mul_eq_iff_eq_mul.mpr (inl_mul_sectionMap _ z.val).symm
    have hu' : u.val ∈ D.liftedLevel i := by
      rw [he]
      exact (D.mem_liftedLevel_iff i _).mpr ⟨rfl,hz⟩
    have hj : j i c = D.kpTraceCoefficient a := Subtype.ext (D.localEmbedding_inl i a)
    have hzu : c * u = z := mul_inv_cancel_left c z
    rw [← hzu, map_mul, hj, map_mul ψ, hi u hu', mul_one, Subgroup.coe_mul, mul_assoc]
    change f i (inl (D.localCocycle i) a * (u.val * g)) * _ = _
    rw [hf.genuine, hu _ ((D.liftedLevel i).mul_mem hu' hg), mul_one, ← Units.val_mul, hc, Units.val_one]
  · rw [ite_eq_right hz, show f i (z.val * g) = 0 from ?_, zero_mul]
    by_contra hn
    have hm : z.val.right * g.right ∈ K i := hs _ hn
    exact hz (by simpa using (K i).mul_mem hm ((K i).inv_mem ((D.mem_liftedLevel_iff i _).mp hg).2))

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
/-- Factor the central average of every restricted tensor transforming by the inverse
coefficient character and supported over the levels at almost all places. -/
theorem exists_kpTrace_cover_tensor
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
    ∃ (m : ∀ i, Measure (Z i)) (c : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ (χ : A →* ℂˣ), (∀ a, χ a * ω (kpTraceCentreSnd e (D.kpTraceCoefficient a)) = 1) →
      ∀ f : ∀ i, L i → ℂ, D.IsGenuineLocalFactors χ f → (∀ i, Continuous (f i)) →
      (∀ i, HasCompactSupport (f i)) → (∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → g.right ∈ K i) →
      Continuous (D.restrictedTensor f) ∧ HasCompactSupport (D.restrictedTensor f) ∧
      ∀ x : D.RestrictedLocalCovers,
        centerAverage ν ω (kpTraceSplitAverage e α (D.restrictedTensor f)) (e (D.coverMap x)).2 =
          (∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i)) * c := by
  let := D.adelic_isTopologicalGroup hOpen
  have hq := (D.coverMap_isOpenQuotientMap hOpen).isQuotientMap
  have hp := proper_projection D.cocycle (D.adelicProjection_isLocalHomeomorph hOpen hπ)
  have ha (i : ι) := proper_projection _ (hπ i)
  have he (x : D.RestrictedLocalCovers) (i : ι) :
      projection D.cocycle (D.coverMap x) i = projection (D.localCocycle i) (x i) := rfl
  obtain ⟨m,c,hm,hc,h⟩ := exists_normalized_product D.coverMap_mem_center_iff e α ν hq hp ha he hK
  refine ⟨m,c,hm,hc,fun ω hω χ hχ f hf hf' hfK ht => ?_⟩
  have hprod : kpTraceProjectedProduct D.coverMap (fun i => (K i : Set (G i)))
      (fun i => projection (D.localCocycle i)) f (D.restrictedTensor f) :=
    ⟨hf',hfK,hf.eventually_eq_one,ht,hf.restrictedTensor_coverMap⟩
  obtain ⟨hcont,hcomp⟩ := hprod.global hq hp (fun i => (hπ i).continuous) he (hK.mono fun _ hi => hi.1)
  refine ⟨hcont,hcomp,h ω hω f _ hprod ?_⟩
  exact D.kpTrace_tensor_tail hOpen (ω.comp (kpTraceCentreSnd e))
    (hω.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)) hχ hf ht

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
