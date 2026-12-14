import Langlands.Covering.KazhdanPatterson.KPTraceProjectedProduct

/-! # Central averages of ordinary restricted tensors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.kpTraceCentreCoordinates

open Filter Function _root_.MeasureTheory _root_.Topology
open scoped RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  (q : (Πʳ i, [G i, K i]) ≃ₜ* H)

local notation "Z" => fun i => Subgroup.center (G i)

theorem linear_centre (x : Πʳ i, [G i, K i]) :
    q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Z i :=
  kpTrace_mem_center_iff q.toMonoidHom q.surjective
    (fun i => q.injective.comp (RestrictedProduct.mulSingle_injective K i)) x

/-- The product of local tests in restricted product coordinates. -/
def linearTensor (f : ∀ i, G i → ℂ) (g : H) : ℂ := ∏ᶠ i, f i (q.symm g i)

theorem linearTensor_apply (f : ∀ i, G i → ℂ) (x : Πʳ i, [G i, K i]) :
    linearTensor q f (q x) = ∏ᶠ i, f i (x i) := by
  simp only [linearTensor, q.symm_apply_apply]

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
/-- Continuous compactly supported local tests equal to the level indicators almost
everywhere give a global compact test with a factored central average. -/
theorem exists_kpTrace_linear_tensor
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
    ∃ (m : ∀ i, Measure (Z i)) (c : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ f : ∀ i, G i → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
      (∀ᶠ i in cofinite, ∀ g, f i g = if g ∈ K i then 1 else 0) →
      Continuous (linearTensor q f) ∧ HasCompactSupport (linearTensor q f) ∧
      ∀ x : Πʳ i, [G i, K i],
        centerAverage ν ω (kpTraceSplitAverage e α (linearTensor q f)) (e (q x)).2 =
          (∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i)) * c := by
  have hq : IsQuotientMap q.toMonoidHom := q.toHomeomorph.isQuotientMap
  have hp : IsProperMap q.symm := q.symm.toHomeomorph.isProperMap
  have ha (i : ι) : IsProperMap (id : G i → G i) := isProperMap_id
  have he (x : Πʳ i, [G i, K i]) (i : ι) : q.symm (q.toMonoidHom x) i = id (x i) := by
    change q.symm (q x) i = x i
    rw [q.symm_apply_apply]
  obtain ⟨m,c,hm,hc,h⟩ := exists_normalized_product (q := q.toMonoidHom) (linear_centre q)
    e α ν hq hp ha he hK
  refine ⟨m,c,hm,hc,fun ω hω f hf hfK ht => ?_⟩
  have hprod : kpTraceProjectedProduct q.toMonoidHom (fun i => (K i : Set (G i)))
      (fun i => (id : G i → G i)) f (linearTensor q f) := by
    refine ⟨hf,hfK,?_,?_,linearTensor_apply q f⟩
    · exact ht.mono fun i hi g hg => (hi g).trans (ite_eq_left hg)
    · exact ht.mono fun i hi g hg => by
        by_contra hn
        exact hg ((hi g).trans (ite_eq_right hn))
  obtain ⟨hcont,hcomp⟩ := hprod.global hq hp (fun _ => continuous_id) he (hK.mono fun _ hi => hi.1)
  refine ⟨hcont,hcomp,h ω hω f _ hprod ?_⟩
  let ψ := ω.comp (kpTraceCentreSnd e)
  have hψ : Continuous ψ := hω.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)
  filter_upwards [ht, single_tail q.toMonoidHom (linear_centre q) hq.continuous ψ hψ] with i hi hi'
  intro g hg z
  change f i (z.val * g) * (ψ (single q.toMonoidHom (linear_centre q) i z) : ℂ) =
    if z.val ∈ K i then 1 else 0
  rw [hi]
  by_cases hz : z.val ∈ K i
  · rw [ite_eq_left hz, ite_eq_left ((K i).mul_mem hz hg), hi' _ hz, Units.val_one, one_mul]
  · have hm' : z.val * g ∉ K i := fun hzg => hz (by simpa using (K i).mul_mem hzg ((K i).inv_mem hg))
    rw [ite_eq_right hz, ite_eq_right hm', zero_mul]

end Langlands.KazhdanPatterson.kpTraceCentreCoordinates
