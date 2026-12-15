import Langlands.Covering.KazhdanPatterson.KPArchCoverAssembly
import Langlands.Covering.KazhdanPatterson.KPArchMatchingTest

/-! # Descent of the product of archimedean matching tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson
open KTheory NumberField Filter Global RealReductive _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "E" => fun v : V => (D.localCocycle v).Extension
local notation "B" => (∀ v : I, (E) (.inr v))
local notation "G" => kpPureArchimedeanSubgroup D
open NormalizedTwoCocycle.Extension (sectionMap inl_mul_sectionMap)
open HarmonicAnalysis.Distribution _root_.MeasureTheory

variable (χ : A →* ℂˣ) (u : ∀ v : NumberField.InfinitePlace K, (D.localCocycle (.inr v)).Extension → ℂ)

/-- The product test in the adelic coefficient and matrix coordinates. -/
def kpArchTensor (g : G) : ℂ :=
  (χ g.val.left : ℂ) * ∏ v, u v (sectionMap (D.localCocycle (.inr v)) (g.val.right (.inr v)))

variable (hu : ∀ v a y, u v (inl (D.localCocycle (.inr v)) a * y) = (χ a : ℂ) * u v y)

include hu in
theorem kpArchTensor_assembly (x : B) :
    kpArchTensor D χ u (kpArchAssembly D x) = ∏ v, u v (x v) := by
  rw [kpArchTensor, kpArchAssembly_left]
  have hm := map_prod ((Units.coeHom ℂ).comp χ) (fun v => (x v).left) Finset.univ
  simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hm
  simp only [kpArchAssembly_right, hm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← hu, inl_mul_sectionMap]

theorem kpArchTensor_coefficient (a : A) (g h : G) (ha : h.val = inl D.cocycle a * g.val) :
    kpArchTensor D χ u h = (χ a : ℂ) * kpArchTensor D χ u g := by
  simp [kpArchTensor, ha, mul_assoc]

variable [∀ j, TopologicalSpace (D.localCocycle j).Extension] [∀ j, IsTopologicalGroup (D.localCocycle j).Extension]
  (ho : ∀ᶠ j in cofinite, IsOpen (D.liftedLevel j : Set (D.localCocycle j).Extension))
  (hp : ∀ j, IsLocalHomeomorph (projection (D.localCocycle j)))

include hu ho hp in
theorem continuous_kpArchTensor [Finite A] (hc : ∀ v, Continuous (u v)) :
    letI := D.adelicTopology
    Continuous (kpArchTensor D χ u) := by
  let := D.adelicTopology
  apply (isOpenQuotientMap_kpArchAssembly D ho hp).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def, kpArchTensor_assembly D χ u hu]
  exact continuous_finsetProd _ fun v _ => (hc v).comp (continuous_apply v)

include hu ho hp in
theorem hasCompactSupport_kpArchTensor [Finite A] (hs : ∀ v, HasCompactSupport (u v)) :
    letI := D.adelicTopology
    HasCompactSupport (kpArchTensor D χ u) := by
  let := D.adelicTopology
  have : T2Space G := (kpPureArchimedeanCover K n r A D ho hp).2.1
  apply HasCompactSupport.intro ((isCompact_univ_pi (s := fun v => tsupport (u v))
    (fun v => (hs v).isCompact)).image (continuous_kpArchAssembly D ho))
  intro g hg
  obtain ⟨x,rfl⟩ := kpArchAssembly_surjective D g
  rw [kpArchTensor_assembly D χ u hu]
  by_contra hn
  exact hg ⟨x,fun v _ => subset_tsupport (u v) (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ v) h)),rfl⟩

namespace KPArchRadial
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c) (he : Even n)
local notation "T" => kpPureArchimedeanSubgroup C.datum

/-- A continuous compact test on the pure subgroup with the prescribed matching factors. -/
theorem exists_matchingArchTensor
    {f : ∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ}
    (hf : ∀ v, IsSphericalTest v (f v)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    ∃ u : ∀ v : I, (C.datum.localCocycle (.inr v)).Extension → ℂ,
      (∀ v, IsMatchingTest C he (f v) (u v)) ∧
      let φ := kpArchTensor C.datum C.ε.val⁻¹ u
      Continuous φ ∧ HasCompactSupport φ ∧
      (∀ x, φ (kpArchAssembly C.datum x) = ∏ v, u v (x v)) ∧
      ∀ [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsHaarMeasure], Integrable φ μ := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  choose u hu using fun v => exists_matchingTest C he (hf v)
  have hc := continuous_kpArchTensor C.datum C.ε.val⁻¹ u (fun v => (hu v).2.2.1)
    C.levels C.proj (fun v => (hu v).1)
  have hs := hasCompactSupport_kpArchTensor C.datum C.ε.val⁻¹ u (fun v => (hu v).2.2.1)
    C.levels C.proj (fun v => (hu v).2.1)
  refine ⟨u,hu,hc,hs,kpArchTensor_assembly C.datum C.ε.val⁻¹ u (fun v => (hu v).2.2.1),?_⟩
  intro _ _ μ _
  exact hc.integrable_of_hasCompactSupport hs

end KPArchRadial
end Langlands.KazhdanPatterson
