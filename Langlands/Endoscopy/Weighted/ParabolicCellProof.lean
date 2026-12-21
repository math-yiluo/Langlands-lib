import Langlands.Endoscopy.Weighted.ParabolicCell
import Langlands.Analysis.Local.CompactFactorizationBochner

/-! # Quotient integration on one open parabolic cell -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure QuotientIntegration Topology
open scoped ENNReal

universe g m u x

namespace ParabolicCell

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  (i : M →ₜ* G) (j : U →ₜ* G) (K : OpenSubgroup G)

omit [IsTopologicalGroup M] [IsTopologicalGroup U] in
private theorem cell_open : IsOpen {g : G | ∃ a b, (i a * j b)⁻¹ * g ∈ K} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro g ⟨a, b, h⟩
  exact ⟨(fun y => (i a * j b)⁻¹ * y) ⁻¹' (K : Set G), fun _ hy => ⟨a, b, hy⟩,
    K.isOpen.preimage (continuous_const.mul continuous_id), h⟩

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

/-- Inverse left multiplication by a product of two factors lifts to a skew product
of left translations. The embedding of the second factor makes the lift continuous. -/
private theorem lift_translation (hj : IsClosedEmbedding j)
    (hnorm : ∀ (a : M) (b : U), ∃ c : U, j b * i a = i a * j c)
    (dm : Measure M) [SFinite dm] [dm.IsMulLeftInvariant]
    (du : Measure U) [SFinite du] [du.IsMulLeftInvariant] (p : M × U) :
    ∃ σ : M × U → M × U, MeasurePreserving σ (dm.prod du) (dm.prod du) ∧
      ∀ z, i (σ z).1 * j (σ z).2 = (i p.1 * j p.2)⁻¹ * (i z.1 * j z.2) := by
  choose d hd using fun a => hnorm a p.2⁻¹
  have hd' : j ∘ d = fun a => (i a)⁻¹ * (j p.2⁻¹ * i a) := by
    funext a
    rw [Function.comp_apply, hd, inv_mul_cancel_left]
  have hdcont : Continuous d := hj.isInducing.continuous_iff.mpr (by
    rw [hd']
    exact i.continuous.inv.mul (continuous_const.mul i.continuous))
  let l (a : M) := p.1⁻¹ * a
  refine ⟨fun z => (l z.1, d (l z.1) * z.2), ?_, ?_⟩
  · refine (measurePreserving_mul_left dm p.1⁻¹).skew_product
      (g := fun a b => d (l a) * b) ?_ (Filter.Eventually.of_forall fun a =>
        map_mul_left_eq_self du (d (l a)))
    exact ((hdcont.comp (continuous_const.mul continuous_fst)).mul continuous_snd).measurable
  · intro z
    change i (l z.1) * j (d (l z.1) * z.2) = _
    rw [map_mul j, ← mul_assoc, ← hd, mul_inv_rev, map_inv j]
    simp only [l, map_mul, map_inv, mul_assoc]

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- With the compact coordinate last, multiplication gives the restricted ambient
measure times the mass of the pairs whose product belongs to the compact subgroup. -/
private theorem ambient (hj : IsClosedEmbedding j)
    (hnorm : ∀ (a : M) (b : U), ∃ c : U, j b * i a = i a * j c)
    (hsplit : ∀ (a : M) (b : U), i a * j b ∈ K → i a ∈ K)
    (dg : Measure G) [SFinite dg] [dg.IsMulLeftInvariant]
    (dm : Measure M) [SFinite dm] [dm.IsMulLeftInvariant]
    (du : Measure U) [SFinite du] [du.IsMulLeftInvariant] :
    MeasurePreserving (fun p : M × U × G => i p.1 * (j p.2.1 * p.2.2))
      (dm.prod (du.prod (dg.restrict (K : Set G))))
      ((dm (i ⁻¹' (K : Set G)) * du (j ⁻¹' (K : Set G))) •
        dg.restrict {g : G | ∃ a b, (i a * j b)⁻¹ * g ∈ K}) := by
  let P (z : M × U) := i z.1 * j z.2
  have hP : Measurable P :=
    ((i.continuous.comp continuous_fst).mul (j.continuous.comp continuous_snd)).measurable
  have hvol : P ⁻¹' (K : Set G) = (i ⁻¹' (K : Set G)) ×ˢ (j ⁻¹' (K : Set G)) := by
    ext z
    change i z.1 * j z.2 ∈ K ↔ i z.1 ∈ K ∧ j z.2 ∈ K
    constructor
    · intro hz
      have ha := hsplit _ _ hz
      exact ⟨ha, (K.toSubgroup.mul_mem_cancel_left ha).mp hz⟩
    · exact fun h => K.mul_mem h.1 h.2
  have hmap := CompactFactorization.map_restrict_prod_mul_of_subset dg K.toSubgroup
    K.isOpen.measurableSet (dm.prod du) P hP (lift_translation i j hj hnorm dm du)
    _ (cell_open i j K).measurableSet (by
      rintro y ⟨a, b, h⟩
      exact ⟨(a, b), _, h, (mul_inv_cancel_left (P (a, b)) y).symm⟩) (by
      intro z k hk
      exact ⟨z.1, z.2, by simpa only [P, inv_mul_cancel_left] using (show k ∈ K from hk)⟩)
  change ((dg.restrict (K : Set G)).prod (dm.prod du)).map _ =
    (dm.prod du) (P ⁻¹' (K : Set G)) • _ at hmap
  rw [hvol, prod_prod] at hmap
  have hfac : MeasurePreserving (CompactFactorization.factorizationMap P)
      ((dg.restrict (K : Set G)).prod (dm.prod du)) _ :=
    ⟨(hP.comp measurable_snd).mul measurable_fst, hmap⟩
  have h := hfac.comp (measurePreserving_swap.comp
    ((measurePreserving_prodAssoc dm du (dg.restrict (K : Set G))).symm _))
  change MeasurePreserving (fun p : M × U × G => i p.1 * j p.2.1 * p.2.2) _ _ at h
  simpa only [mul_assoc] using h

variable [T2Space G] [LocallyCompactSpace G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  (A : Subgroup M) (H : Subgroup G)
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- Descent of a product measure formula on the preimage of a measurable quotient set.
Each slice of a normalizing function for `H` normalizes the corresponding `A`-orbits. -/
private theorem descend_product {X : Type x} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (t : X → G) (ht : Continuous t)
    (hA : IsClosed (A : Set M)) (hH : IsClosed (H : Set G))
    (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = i a.val)
    (dm : Measure M) [dm.IsHaarMeasure] (dg : Measure G) [dg.IsHaarMeasure]
    (da : Measure A) [da.IsHaarMeasure] [da.IsMulRightInvariant]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant] (heq : da.map e = dh)
    (ν : Measure (LeftQuotient A)) (ω : Measure (LeftQuotient H))
    (hν : IsCompatible A dm da ν) (hω : IsCompatible H dg dh ω)
    (μ : Measure X) [SFinite μ] (c : ℝ≥0∞) (B : Set (LeftQuotient H)) (hB : MeasurableSet B)
    (hG : MeasurePreserving (fun p : M × X => i p.1 * t p.2) (dm.prod μ)
      (c • dg.restrict (leftQuotientMap H ⁻¹' B))) :
    MeasurePreserving (quotientProductMap A H i t (fun a => he a ▸ (e a).property))
      (ν.prod μ) (c • ω.restrict B) := by
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : ν.Regular := hν.regular
  let q := quotientProductMap A H i t (fun a => he a ▸ (e a).property)
  have hq : Measurable q := (continuous_quotientProductMap A H i t ht _).measurable
  have hπ : Measurable (leftQuotientMap H) := continuous_quotient_mk'.measurable
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH dh
  have hslice (x : X) : IsNormalizingFunction A da (fun m => (ρ (i m * t x) : ℝ≥0∞)) := by
    refine ⟨hρ.measurable.comp (i.continuous.mul_const (t x)).measurable, ?_⟩
    intro m
    have hpres : MeasurePreserving e da dh := ⟨e.continuous.measurable, heq⟩
    have hmeas : Measurable (fun a : H => (ρ (a.val * (i m * t x)) : ℝ≥0∞)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const _).measurable
    have h := (hpres.lintegral_comp hmeas).trans (hρ.lintegral_eq_one (i m * t x))
    simpa only [he, map_mul, mul_assoc] using h
  refine ⟨hq, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  let F (g : G) := f (leftQuotientMap H g) * (ρ g : ℝ≥0∞)
  have hF : Measurable F := (hf.comp hπ).mul hρ.measurable
  have hquot : (∫⁻ g in leftQuotientMap H ⁻¹' B, F g ∂dg) = ∫⁻ y in B, f y ∂ω := by
    rw [← lintegral_indicator (hπ hB), ← lintegral_indicator hB,
      hω.lintegral_eq_lintegral_mul_comp hH hρ (hf.indicator hB)]
    apply lintegral_congr
    intro g
    exact Set.indicator_mul_left _ (f ∘ leftQuotientMap H) (fun y => (ρ y : ℝ≥0∞))
      (i := g)
  rw [lintegral_map hf hq, lintegral_prod_symm' (fun p => f (q p)) (hf.comp hq)]
  calc
    _ = ∫⁻ x, ∫⁻ m, F (i m * t x) ∂dm ∂μ := by
      apply lintegral_congr
      intro x
      exact hν.lintegral_eq_lintegral_mul_comp hA (hslice x)
        (hf.comp (hq.comp (measurable_id.prodMk (measurable_const (a := x)))))
    _ = ∫⁻ p : M × X, F (i p.1 * t p.2) ∂(dm.prod μ) :=
      (lintegral_prod_symm' _ (hF.comp hG.measurable)).symm
    _ = ∫⁻ g, F g ∂(c • dg.restrict (leftQuotientMap H ⁻¹' B)) := hG.lintegral_comp hF
    _ = _ := by rw [lintegral_smul_measure, lintegral_smul_measure, hquot]

end ParabolicCell

/-- Quotient Haar measure on a single right translate of the open parabolic cell. -/
theorem parabolicCell : ParabolicCellStatement.{g,m,u} := by
  intro G _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ U _ _ _ _ _ _ _ _
    i j K hi hj hK hnorm hsplit A H hA hH _ _ _ _ _ _ _ _ e he
    dg _ dm _ du _ da _ _ dh _ _ heq ν ω hν hω n cell region c q
  let B := leftQuotientMap H '' cell
  have hB : IsOpen B :=
    (leftQuotient_isOpenQuotientMap H).isOpenMap _ (ParabolicCell.cell_open i j K)
  have hc : 0 < c := pos_iff_ne_zero.mpr <| mul_ne_zero
    ((K.isOpen.preimage i.continuous).measure_pos dm ⟨1, by simp⟩).ne'
    ((K.isOpen.preimage j.continuous).measure_pos du ⟨1, by simp⟩).ne'
  have hfin : c < ⊤ := ENNReal.mul_lt_top (hi.isCompact_preimage hK).measure_lt_top
    (hj.isCompact_preimage hK).measure_lt_top
  refine ⟨(rightTranslate H n).isOpenMap _ hB, hc, hfin, ?_⟩
  -- The cell is saturated because each element of H comes from the Levi stabilizer.
  have hsat : leftQuotientMap H ⁻¹' B = cell := by
    ext g
    constructor
    · rintro ⟨y, ⟨a, b, hk⟩, hy⟩
      have hgy : g * y⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact hy)
      obtain ⟨d, hd⟩ := e.surjective ⟨_, hgy⟩
      have hd' : i d.val = g * y⁻¹ := (he d).symm.trans (congrArg Subtype.val hd)
      have hg : g = i d.val * y := by rw [hd', inv_mul_cancel_right]
      refine ⟨d.val * a, b, ?_⟩
      rw [map_mul, mul_assoc, hg, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hk
    · exact fun hg => ⟨g, hg, rfl⟩
  have hu := ParabolicCell.descend_product i A H (fun p : U × G => j p.1 * p.2)
    ((j.continuous.comp continuous_fst).mul continuous_snd) hA hH e he dm dg da dh heq
    ν ω hν hω (du.prod (dg.restrict (K : Set G))) c B hB.measurableSet (by
      rw [hsat]
      exact ParabolicCell.ambient i j K hj hnorm hsplit dg dm du)
  have ht := (hω.right_invariant n).restrict_image_emb
    (rightTranslate H n).toMeasurableEquiv.measurableEmbedding B
  refine ht.comp ⟨hu.measurable, ?_⟩
  rw [Measure.map_smul _ hu.measurable.aemeasurable, hu.map_eq, smul_smul,
    ENNReal.inv_mul_cancel hc.ne' hfin.ne, one_smul]

end Langlands.Endoscopy.Weighted
