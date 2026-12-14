import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestDescent
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestProduct
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace

/-! # Covered products of tests at a fixed central character -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open Filter Topology MeasureTheory
open scoped Classical
namespace Langlands.KazhdanPatterson

open Global TraceFormula QuotientIntegration
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "I" => KTheory.NumberFieldPlace K
local notation "Y" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "Z" => Subgroup.center D.cocycle.Extension

/-- Restrict an adelic central character along the local embedding before
passing to the quotient by the lifted positive scalars. -/
def kpTraceCoverRestriction (η : Z →* ℂˣ) (i : I) :
    Subgroup.center (D.localCocycle i).Extension →* ℂˣ :=
  η.comp (((D.localEmbedding i).comp (Subgroup.center _).subtype).codRestrict _
    fun z => D.localEmbedding_mem_center i z.property)

omit [NeZero n] in
private theorem central_tuple (g : D.RestrictedLocalCovers) (hg : D.coverMap g ∈ Z) (i : I) :
    g i ∈ Subgroup.center (D.localCocycle i).Extension := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply D.localEmbedding_injective i
  let j := RestrictedProduct.mulSingleMonoidHom D.liftedLevel i
  have he : j (x * g i) * (j (g i))⁻¹ * g = j x * g := by
    rw [map_mul, mul_inv_cancel_right]
  have ht : j (g i * x) * (j (g i))⁻¹ * g = g * j x := by
    apply RestrictedProduct.ext
    intro k
    change Pi.mulSingle (M := fun v => (D.localCocycle v).Extension) i (g i * x) k * (Pi.mulSingle (M := fun v => (D.localCocycle v).Extension) i (g i) k)⁻¹ * g k =
      g k * Pi.mulSingle (M := fun v => (D.localCocycle v).Extension) i x k
    by_cases hk : k = i
    · subst k; simp
    · simp [Pi.mulSingle_eq_of_ne hk]
  refine mul_right_cancel (show _ * D.coverMap ((j (g i))⁻¹ * g) = _ * _ from ?_)
  change D.coverMap (j (x * g i)) * _ = D.coverMap (j (g i * x)) * _
  rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, he, ht, map_mul, map_mul,
    Subgroup.mem_center_iff.mp hg]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

include hσ hr hOpen hπ hA in
/-- Realize a restricted product of local full tests as the full average of
an anti-genuine compact test on the quotient by the lifted split centre. -/
theorem exists_kpTraceCoverProduct (ε : FaithfulCoefficientCharacter A)
    (η : Z →* ℂˣ) (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup D σ → η z = 1)
    (he : ∀ a, η ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε.val a)
    (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
    (hn : ν ≠ 0) [IsFiniteMeasure ν] {f : ∀ v : I, (D.localCocycle v).Extension → ℂ}
    (hf : IsKPRestrictedTest D.liftedLevel (kpTraceCoverRestriction D η) f) :
    letI := D.adelicTopology
    Continuous η → ∀ [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure (Subgroup.center Y)) [μ.IsHaarMeasure],
      ∃ t : KPTraceCentralTest Γ, t.μ = μ ∧
        (∀ (z : Z) (y : Subgroup.center Y), q z.val = y.val → t.ω y = η z) ∧
        kpTraceAntiGenuine ((q).comp (inl D.cocycle)) ε t.f ∧
        KPTraceCoverData.IsCoverProduct D t.full f ∧
        Function.support t.f ⊆ Function.support t.full := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  intro hη _ _ μ _
  obtain ⟨Ω, hΩ, htr, hres⟩ := kpTraceSplit_character D σ hr hOpen hπ hA η ht hη
  let p := (q).comp D.coverMap
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hp : IsKPTestQuotient p Ω (kpTraceCoverRestriction D η) := by
    refine ⟨(hq.comp (D.coverMap_isOpenQuotientMap hOpen)).isQuotientMap, ?_, hΩ, ?_⟩
    · intro z hz
      exact central_tuple D z ((kpTraceSplit_center_iff D hr hOpen hπ hA _).mp hz)
    · intro i z hz
      refine hres ⟨_, D.localEmbedding_mem_center i z.property⟩ ⟨_, hz⟩ ?_
      change p (RestrictedProduct.mulSingle D.liftedLevel i z.val) = p _
      apply congrArg p
      congr 1
      exact Subsingleton.elim _ _
  obtain ⟨F, hF, hprod⟩ := hp.descend hf
  obtain ⟨B, hB, hC⟩ := kpTrace_split_center_compact D σ hσ hr hOpen hπ hA ν hν hn
  let j := ((q).comp (inl D.cocycle)).codRestrict (Subgroup.center Y) fun a =>
    (kpTraceSplit_center_iff D hr hOpen hπ hA _).mpr (D.cocycle.inl_mem_center a)
  obtain ⟨t, hfull, hm, hw, hanti, hs⟩ := hF.realize μ j Γ hΩ htr hB hC
  refine ⟨t, hm, hw.symm ▸ hres, ?_, ?_, by rwa [hfull]⟩
  · intro a g
    have hj : Ω (j a) = ε.val a := (hres ⟨_, D.cocycle.inl_mem_center a⟩ (j a) rfl).trans (he a)
    rw [← hj, Units.val_inv_eq_inv_val]
    exact hanti a g
  · rw [hfull]
    filter_upwards [hf.product] with S hS g hg
    exact (hprod g).trans (hS g hg)

end Langlands.KazhdanPatterson
