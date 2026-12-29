import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutAction
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Cutoff integrals for proper homomorphisms with common image -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped Classical NNReal

private theorem sum_over_kernel {A B Z : Type} [Group A] [Group Z]
    (f : A →* Z) (j : B → Z) (hj : Function.Injective j) (h : range f = range j)
    (q : ℕ) (hq : 0 < q) (hk : Nat.card f.ker = q)
    (v : B → ℂ) (hv : ∑' b, v b = 1) (w : A → ℂ)
    (hw : ∀ a b, f a = j b → w a = v b) : ∑' a, w a = (q : ℂ) := by
  choose t ht using fun b => show ∃ a, f a = j b from h.symm.subset (mem_range_self b)
  let p : B × f.ker → A := fun z => t z.1 * z.2.val
  have hp (z : B × f.ker) : f (p z) = j z.1 := by
    unfold p
    rw [map_mul,MonoidHom.mem_ker.mp z.2.property,mul_one,ht]
  have hinj : Function.Injective p := by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have hbc : b = c := hj ((hp (b,x)).symm.trans ((congrArg f he).trans (hp (c,y))))
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show t b * x.val = t b * y.val from he)))
  have hsurj : Function.Surjective p := by
    intro a
    obtain ⟨b,hb⟩ := h.subset (mem_range_self a)
    have hm : (t b)⁻¹ * a ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,ht,hb,inv_mul_cancel]
    exact ⟨(b,⟨_,hm⟩),mul_inv_cancel_left _ _⟩
  let e := Equiv.ofBijective p ⟨hinj,hsurj⟩
  have hs : Summable v := by
    by_contra hn
    exact one_ne_zero (hv.symm.trans (tsum_eq_zero_of_not_summable hn))
  let := Nat.finite_of_card_ne_zero (show Nat.card f.ker ≠ 0 by rw [hk]; exact hq.ne')
  let := Fintype.ofFinite f.ker
  let V : B × f.ker → ℂ := fun z => v z.1
  have hV : Summable V := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [V,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hs.norm.mul_left _
  have he : w ∘ e = V := funext fun z => hw _ _ (hp z)
  rw [← e.tsum_eq w]
  change ∑' z, (w ∘ e) z = _
  rw [he,hV.tsum_prod]
  simp only [V,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,hk,tsum_mul_left,hv,mul_one]

section Pullback
variable {X Z : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  {Λ : Subgroup X} [DiscreteTopology Λ]

omit [IsTopologicalGroup Z] [T2Space Z] in
private theorem cutoff_image_integral [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsHaarMeasure] {w : X → ℂ} (hw : kpTraceCutoff Λ w)
    (f : X →* Z) (S : Subgroup Z) [MeasurableSpace S] [BorelSpace S]
    (F : X →* S) (hF : IsProperMap F) (he : ∀ x, (F x).val = f x)
    (R : Subgroup Z) (hr : Λ.map f = R) {v : S → ℂ} (hv : kpTraceCutoff (R.subgroupOf S) v)
    (q : ℕ) (hq : 0 < q) (hk : Nat.card (f.comp Λ.subtype).ker = q) :
    (∫ x, w x ∂μ) = (q : ℂ)⁻¹ * ∫ z, v z ∂μ.map F := by
  let j := fun b : R.subgroupOf S => b.val.val
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext h)
  have him : range (f.comp Λ.subtype) = range j := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      have ha : (F a.val).val ∈ R := by rw [he,← hr]; exact ⟨_,a.property,rfl⟩
      exact ⟨⟨F a.val,ha⟩,he _⟩
    · rintro _ ⟨b,rfl⟩
      have hb : b.val.val ∈ Λ.map f := by rw [hr]; exact b.property
      obtain ⟨a,ha,he'⟩ := hb
      exact ⟨⟨a,ha⟩,he'⟩
  have hu : kpTraceCutoff Λ (fun x => (q : ℂ)⁻¹ * v (F x)) := by
    refine ⟨continuous_const.mul (hv.1.comp hF.continuous),?_,?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (hF.isCompact_preimage hv.2.1.isCompact)
      intro x hx
      exact subset_closure (mul_ne_zero_iff.mp hx).2
    · intro x
      rw [tsum_mul_left]
      have hsum := sum_over_kernel (f.comp Λ.subtype) j hj him q hq hk _ (hv.2.2 (F x))
        (fun a : Λ => v (F (a.val * x))) (by
          intro a b hab
          have h' : F a.val = b.val := Subtype.ext ((he a.val).trans hab)
          rw [map_mul,h'])
      rw [hsum,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')]
  have hh := hw.independent μ hu (H := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at hh
  rw [hh,integral_const_mul,integral_map hF.continuous.measurable.aemeasurable hv.1.aestronglyMeasurable]

omit [IsTopologicalGroup X] [T2Space X] [DiscreteTopology Λ] in
private theorem cutoff_on_image [LocallyCompactSpace Z] [SecondCountableTopology Z]
    (f : X →* Z) (hf : IsProperMap f) {w : X → ℂ} (hw : kpTraceCutoff Λ w)
    [DiscreteTopology (Λ.map f)] :
    ∃ v, kpTraceCutoff ((Λ.map f).subgroupOf f.range) v := by
  let S := f.range
  let : MeasurableSpace S := borel _
  have : BorelSpace S := ⟨rfl⟩
  have : LocallyCompactSpace S := (show IsClosed (S : Set Z) from hf.isClosed_range).locallyCompactSpace
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology _
  let := TraceFormula.discreteTopology_subgroupOf (Λ.map f) S
  have hc : Continuous f.rangeRestrict := hf.continuous.subtype_mk _
  refine exists_kpTraceCutoff ((Λ.map f).subgroupOf S) (hw.2.1.isCompact.image hc) ?_
  intro z
  obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective z
  obtain ⟨a,ha⟩ : ∃ a : Λ, w (a.val * x) ≠ 0 := by
    by_contra! h
    have := hw.2.2 x
    simp [h] at this
  exact ⟨⟨f.rangeRestrict a.val,⟨_,a.property,rfl⟩⟩,a.val * x,subset_closure ha,map_mul f.rangeRestrict _ _⟩
end Pullback

/-- A factor coming from a finite kernel on one lattice is offset by
inverse scaling of the corresponding pushforward measure. -/
def KPTraceCutoffImagesStatement : Prop :=
  ∀ {X Y Z : Type} [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [LocallyCompactSpace Z] [SecondCountableTopology Z]
    (Λ : Subgroup X) (Γ : Subgroup Y) [DiscreteTopology Λ] [DiscreteTopology Γ]
    (f : X →* Z) (g : Y →* Z) [DiscreteTopology (Λ.map f)],
    IsProperMap f → IsProperMap g → range f = range g → Λ.map f = Γ.map g →
    ∀ (q : ℕ), 0 < q → Nat.card (f.comp Λ.subtype).ker = q → Nat.card (g.comp Γ.subtype).ker = 1 →
    ∀ (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure Y) [ν.IsHaarMeasure],
    ν.map g = (q : ℝ≥0)⁻¹ • μ.map f →
    ∀ {w : X → ℂ} {v : Y → ℂ}, kpTraceCutoff Λ w → kpTraceCutoff Γ v →
    (∫ x, w x ∂μ) = ∫ y, v y ∂ν

theorem kpTraceCutoffImages : KPTraceCutoffImagesStatement := by
  intro X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Λ Γ _ _ f g _ hf hg he hr q hq hk hl μ _ ν _ hm w v hw hv
  let S := f.range
  let : MeasurableSpace S := borel _
  have : BorelSpace S := ⟨rfl⟩
  have hs : IsClosed (S : Set Z) := hf.isClosed_range
  let F : X →* S := f.rangeRestrict
  let G : Y →* S := g.codRestrict S fun y => he.symm.subset (mem_range_self y)
  have hF : IsProperMap F := isProperMap_of_comp_of_inj (hf.continuous.subtype_mk _)
    continuous_subtype_val hf Subtype.val_injective
  have hG : IsProperMap G := isProperMap_of_comp_of_inj (hg.continuous.subtype_mk _)
    continuous_subtype_val hg Subtype.val_injective
  have hmap : ν.map G = (q : ℝ≥0)⁻¹ • μ.map F := by
    have hi : Topology.IsClosedEmbedding (Subtype.val : S → Z) := hs.isClosedEmbedding_subtypeVal
    apply hi.measurableEmbedding.map_injective
    erw [Measure.map_smul (q : ℝ≥0)⁻¹ (continuous_subtype_val.measurable.aemeasurable (μ := μ.map F)),
      Measure.map_map continuous_subtype_val.measurable hG.continuous.measurable,
      Measure.map_map continuous_subtype_val.measurable hF.continuous.measurable]
    exact hm
  obtain ⟨u,hu⟩ := cutoff_on_image f hf hw
  rw [cutoff_image_integral μ hw f S F hF (fun _ => rfl) _ rfl hu q hq hk,
    cutoff_image_integral ν hv g S G hG (fun _ => rfl) _ hr.symm hu 1 Nat.one_pos hl,
    hmap,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]
  simp

end Langlands.KazhdanPatterson
