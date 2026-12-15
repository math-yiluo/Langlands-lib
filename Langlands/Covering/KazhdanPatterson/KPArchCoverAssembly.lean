import Langlands.Covering.KazhdanPatterson.KPSimpleRootFixedLevelChartFormula
import Langlands.Covering.KazhdanPatterson.KPIntertwiningSeparatedKernels
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Assembly of local covers over the infinite places -/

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
open private finite_projection_coverMap_restrictIn from
  Langlands.Covering.KazhdanPatterson.KPIntertwiningSeparatedKernels

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "E" => fun v : V => (D.localCocycle v).Extension
local notation "B" => (∀ v : I, (E) (.inr v))
local notation "G" => kpPureArchimedeanSubgroup D
local notation "S" => kpArchimedeanPlaces K

private theorem arch_compl : cofinite ≤ 𝓟 (S)ᶜ :=
  le_principal_iff.mpr (Set.finite_range (Sum.inr : I → V)).compl_mem_cofinite

private def archFamily (x : B) : Πʳ j, [(E) j, D.liftedLevel j]_[𝓟 (S)ᶜ] :=
  ⟨Sum.rec (fun _ => 1) x, eventually_principal.mpr (by
    rintro (j | v) h
    · exact (D.liftedLevel (.inl j)).one_mem
    · exact (h ⟨v, rfl⟩).elim)⟩

/-- Insert the identity at every finite place. -/
def kpArchFamily : B →* D.RestrictedLocalCovers where
  toFun x := RestrictedProduct.inclusion _ _ (arch_compl (K := K)) (archFamily D x)
  map_one' := by apply RestrictedProduct.ext; rintro (j | v) <;> rfl
  map_mul' x y := by
    apply RestrictedProduct.ext
    rintro (j | v)
    · exact (one_mul (1 : (E) (.inl j))).symm
    · rfl

omit [NeZero n] in
theorem restrictIn_kpArchFamily (x : B) : D.restrictIn S (kpArchFamily D x) = kpArchFamily D x := by
  apply RestrictedProduct.ext
  rintro (j | v)
  · exact RestrictedProductCocycleData.restrictIn_apply_of_notMem _ (by simp [kpArchimedeanPlaces])
  · exact RestrictedProductCocycleData.restrictIn_apply_of_mem _ ⟨v,rfl⟩

/-- Multiply local cover coordinates into the pure archimedean subgroup. -/
def kpArchAssembly : B →* G :=
  (D.coverMap.comp (kpArchFamily D)).codRestrict _ (fun x => by
    have h := finite_projection_coverMap_restrictIn D (kpArchFamily D x)
    rw [restrictIn_kpArchFamily] at h
    exact h)

theorem kpArchAssembly_left (x : B) : (kpArchAssembly D x).val.left = ∏ v, (x v).left := by
  change (∏ᶠ j, (kpArchFamily D x j).left) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.map Function.Embedding.inr),
    Finset.prod_map]
  · rfl
  · rintro (j | v) h
    · exact (h rfl).elim
    · simp

theorem kpArchAssembly_right (x : B) (v : I) :
    (kpArchAssembly D x).val.right (.inr v) = (x v).right := rfl

theorem kpArchAssembly_surjective : Function.Surjective (kpArchAssembly D) := by
  intro d
  obtain ⟨x,hx,hd⟩ := exists_kpArchimedeanCoverRepresentative D d
  refine ⟨fun v => x (.inr v), Subtype.ext ?_⟩
  rw [← hd]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  rintro (j | v)
  · have h := RestrictedProductCocycleData.restrictIn_apply_of_notMem x
      (show (Sum.inl j : V) ∉ S by simp [kpArchimedeanPlaces])
    rw [hx] at h
    exact h.symm
  · rfl

variable [∀ j, TopologicalSpace (D.localCocycle j).Extension] [∀ j, IsTopologicalGroup (D.localCocycle j).Extension]
  (ho : ∀ᶠ j in cofinite, IsOpen (D.liftedLevel j : Set (D.localCocycle j).Extension))
  (hp : ∀ j, IsLocalHomeomorph (projection (D.localCocycle j)))

include ho in
theorem continuous_kpArchAssembly :
    letI := D.adelicTopology
    Continuous (kpArchAssembly D) := by
  let := D.adelicTopology
  have hf : Continuous (archFamily D) := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    rintro (j | v)
    · exact continuous_const
    · exact continuous_apply v
  exact ((D.coverMap_isOpenQuotientMap ho).continuous.comp
    ((RestrictedProduct.continuous_inclusion (arch_compl (K := K))).comp hf)).subtype_mk _

include ho hp in
theorem isOpenQuotientMap_kpArchAssembly [Finite A] :
    letI := D.adelicTopology
    IsOpenQuotientMap (kpArchAssembly D) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup ho
  have hl (v : I) : T2Space ((E) (.inr v)) ∧ LocallyCompactSpace ((E) (.inr v)) ∧
      SecondCountableTopology ((E) (.inr v)) := by
    obtain ⟨ht,hc,hs⟩ := kpTrace_place_topology K r (.inr v)
    exact kpTrace_local_cover_topology _ (hp (.inr v))
  have : ∀ v : I, T2Space ((E) (.inr v)) := fun v => (hl v).1
  have : ∀ v : I, LocallyCompactSpace ((E) (.inr v)) := fun v => (hl v).2.1
  have : ∀ v : I, SecondCountableTopology ((E) (.inr v)) := fun v => (hl v).2.2
  have hq := isFiniteCentralCover_kpPureArchimedeanProjection D ho hp
  have : LocallyCompactSpace (InfiniteAdelicGL K r) := (infiniteAdelicGLRealReductive K r).locallyCompactSpace
  have : T2Space G := hq.t2Space
  have : LocallyCompactSpace G := hq.locallyCompactSpace
  have hs := kpArchAssembly_surjective D
  have hc := continuous_kpArchAssembly D ho
  exact ⟨hs,hc,(kpArchAssembly D).isOpenMap_of_sigmaCompact hs hc⟩

end Langlands.KazhdanPatterson
