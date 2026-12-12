import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupParabolicOrbitCells
import Mathlib.MeasureTheory.Group.Measure

/-! # The finite parabolic measure decomposition for a subgroup orbit -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function MeasureTheory QuotientIntegration Set

universe u v

section CompactSubgroup

variable {A : Type v} [NormedRing A] (x : A) (K : OpenSubgroup Aˣ)
  (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ))

/-- The subgroup of the ambient units with the two compact and orbit membership conditions. -/
def parabolicCompactOpenSubgroup : OpenSubgroup Aˣ :=
  K ⊓ ⟨conjugationCentralizer x ⊔ Γ, Subgroup.isOpen_mono le_sup_right hΓ⟩

theorem isCompact_parabolicCompactOpenSubgroup (hK : IsCompact (K : Set Aˣ)) :
    IsCompact (parabolicCompactOpenSubgroup x K Γ hΓ : Set Aˣ) :=
  hK.of_isClosed_subset (parabolicCompactOpenSubgroup x K Γ hΓ).isClosed inf_le_left

/-- The compact coordinate given by right multiplication by a fixed representative. -/
def parabolicCompactRightTranslate (k : K) (t : parabolicCompactOpenSubgroup x K Γ hΓ) : K :=
  ⟨t.val, t.property.1⟩ * k

private theorem parabolicCompactQuotientFiber (k : K) :
    leftQuotientMap (parabolicCompactSubgroup x K Γ) ⁻¹'
        {leftQuotientMap (parabolicCompactSubgroup x K Γ) k} =
      (fun t : K => (t * k⁻¹ : K).val) ⁻¹' (parabolicCompactOpenSubgroup x K Γ hΓ : Set Aˣ) := by
  ext t
  change leftQuotientMap (parabolicCompactSubgroup x K Γ) t =
    leftQuotientMap (parabolicCompactSubgroup x K Γ) k ↔
      (t * k⁻¹ : K).val ∈ parabolicCompactOpenSubgroup x K Γ hΓ
  rw [eq_comm]
  constructor
  · intro h
    have ht : t * k⁻¹ ∈ parabolicCompactSubgroup x K Γ :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    exact ⟨(t * k⁻¹ : K).property, ht⟩
  · intro ht
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ht.2)

theorem measurePreserving_parabolicCompactRightTranslate [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    [SecondCountableTopology Aˣ]
    (μG : Measure Aˣ) [μG.IsMulRightInvariant] (k : K) :
    MeasurePreserving (parabolicCompactRightTranslate x K Γ hΓ k)
      (μG.comap (Subtype.val : parabolicCompactOpenSubgroup x K Γ hΓ → Aˣ))
      ((μG.comap (Subtype.val : K → Aˣ)).restrict
        (leftQuotientMap (parabolicCompactSubgroup x K Γ) ⁻¹'
          {leftQuotientMap (parabolicCompactSubgroup x K Γ) k})) := by
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let K₀ := parabolicCompactOpenSubgroup x K Γ hΓ
  let π := leftQuotientMap (parabolicCompactSubgroup x K Γ)
  let inc (t : K₀) : K := ⟨t.val, t.property.1⟩
  let μ₀ := μG.comap (Subtype.val : K₀ → Aˣ)
  let μK := μG.comap (Subtype.val : K → Aˣ)
  let E := (Homeomorph.mulRight k).toMeasurableEquiv
  let D := π ⁻¹' {π k}
  have hinc : Measurable inc := (continuous_subtype_val.subtype_mk _).measurable
  have hpre : E ⁻¹' D = (Subtype.val : K → Aˣ) ⁻¹' (K₀ : Set Aˣ) := by
    rw [show D = π ⁻¹' {π k} from rfl, parabolicCompactQuotientFiber x K Γ hΓ k]
    ext t
    change (t * k * k⁻¹ : K).val ∈ K₀ ↔ (t : Aˣ) ∈ K₀
    rw [mul_inv_cancel_right]
  have hK : MeasurableEmbedding (Subtype.val : K → Aˣ) :=
    K.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hpush :
      (μ₀.map inc).map (Subtype.val : K → Aˣ) =
        (μK.restrict (E ⁻¹' D)).map (Subtype.val : K → Aˣ) := by
    rw [Measure.map_map hK.measurable hinc,
      show (Subtype.val : K → Aˣ) ∘ inc = (Subtype.val : K₀ → Aˣ) from rfl, hpre,
      ← hK.restrict_map μK (K₀ : Set Aˣ)]
    calc
      μ₀.map Subtype.val = μG.restrict (K₀ : Set Aˣ) :=
        map_comap_subtype_coe K₀.isOpen.measurableSet μG
      _ = (μG.restrict (K : Set Aˣ)).restrict (K₀ : Set Aˣ) :=
        (Measure.restrict_restrict_of_subset (show K₀ ≤ K from inf_le_left)).symm
      _ = (μK.map Subtype.val).restrict (K₀ : Set Aˣ) :=
        congrArg (fun μ => μ.restrict (K₀ : Set Aˣ))
          (map_comap_subtype_coe K.isOpen.measurableSet μG).symm
  have hmap : μ₀.map inc = μK.restrict (E ⁻¹' D) := hK.map_injective hpush
  have : μK.IsMulRightInvariant :=
    Measure.IsMulRightInvariant.comap (f := K.toSubgroup.subtype) μG hK
  have hE : MeasurePreserving E μK μK := measurePreserving_mul_right μK k
  refine ⟨E.measurable.comp hinc, ?_⟩
  change μ₀.map (E ∘ inc) = μK.restrict D
  rw [← Measure.map_map E.measurable hinc, hmap, ← E.restrict_map, hE.map_eq]

end CompactSubgroup

variable (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A] {e : A}
  (he : IsIdempotentElem e) (X : Subalgebra.centralizer F ({e} : Set A))
  (hX : (X : A) ∈ regularSet F A) (K : OpenSubgroup Aˣ) (Γ : Subgroup Aˣ)
  (hΓ : IsOpen (Γ : Set Aˣ))

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "J" => conjugationCentralizer X
local notation "Q" => LeftQuotient J
local notation "L" => parabolicLeviSubgroup F X Γ
local notation "K₀" => parabolicCompactOpenSubgroup (X : A) K Γ hΓ

/-- Coordinates on one product cell of the parabolic subgroup orbit. -/
def parabolicMeasureCellTranslate (m : Leviˣ) (k : K) (p : Q × (Upper × K₀)) :
    Q × (Upper × K) :=
  (rightTranslate J m p.1, p.2.1, parabolicCompactRightTranslate (X : A) K Γ hΓ k p.2.2)

variable [MeasurableSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
  [BorelSpace (LeftQuotient (conjugationCentralizer X))]

/-- Restriction to the admissible parabolic coordinates decomposes into a
finite sum of translated product measures. -/
def SubgroupParabolicMeasureDecompositionStatement [SecondCountableTopology Aˣ]
    (νM : Measure Q) [SFinite νM] (ν : Measure Upper) [SFinite ν]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] : Prop :=
  have := ‹BorelSpace Aˣ›;
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer X))›;
  commutator Aˣ ≤ Γ → Γ.FiniteIndex →
  ∃ (ι : Type v) (k : ι → K) (m : ι → Leviˣ),
    Finite ι ∧
    let μ₀ := μG.comap (Subtype.val : K₀ → Aˣ)
    let μK := μG.comap (Subtype.val : K → Aˣ)
    ((νM.prod (ν.prod μK)).restrict
      ((fun p : Q × (Upper × K) => (p.1, p.2.2)) ⁻¹'
        parabolicLeviCompactCell F he X hX K Γ)) =
      Measure.sum fun i =>
        ((νM.restrict (subgroupOrbitCell J L)).prod (ν.prod μ₀)).map
          (parabolicMeasureCellTranslate F X K Γ hΓ (m i) (k i))

theorem subgroupParabolicMeasureDecomposition [SecondCountableTopology Aˣ]
    (hK : IsCompact (K : Set Aˣ))
    (νM : Measure Q) [SFinite νM] (ν : Measure Upper) [SFinite ν]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (hνM : ∀ m : Leviˣ, MeasurePreserving (rightTranslate J m) νM νM) :
    SubgroupParabolicMeasureDecompositionStatement F he X hX K Γ hΓ νM ν μG := by
  intro hcomm hfin
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : (parabolicLeviSubgroup F X Γ).Normal := Subgroup.Normal.of_commutator_le _
    (commutator_le_parabolicLeviSubgroup F X Γ hcomm)
  let π := leftQuotientMap (parabolicCompactSubgroup (X : A) K Γ)
  let D := subgroupOrbitCell J L
  let μ₀ := μG.comap (Subtype.val : K₀ → Aˣ)
  let μK := μG.comap (Subtype.val : K → Aˣ)
  let : CompactSpace K₀ :=
    isCompact_iff_compactSpace.mp (isCompact_parabolicCompactOpenSubgroup (X : A) K Γ hΓ hK)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : μ₀.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := (K₀).toSubgroup.subtype) μG
      (K₀).isOpen.isOpenEmbedding_subtypeVal
  let : μK.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := K.toSubgroup.subtype) μG
      K.isOpen.isOpenEmbedding_subtypeVal
  let : IsFiniteMeasure μ₀ := ⟨isCompact_univ.measure_lt_top⟩
  let : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨ι, k, m, hι, hkinj, hC⟩ := subgroupParabolicOrbitCells F X K Γ he hX hcomm hfin
  let DQ (i : ι) := rightTranslate J (m i) '' D
  let DK (i : ι) := π ⁻¹' {π (k i)}
  let cell (i : ι) : Set (Q × (Upper × K)) := DQ i ×ˢ (univ ×ˢ DK i)
  have hD : MeasurableSet D :=
    (isClopen_subgroupOrbitCell J L (isOpen_parabolicLeviSubgroup F X Γ hΓ)).2.measurableSet
  have hMQ (i) : MeasurableSet (DQ i) :=
    (rightTranslate J (m i)).toMeasurableEquiv.measurableEmbedding.measurableSet_image' hD
  have hMK (i) : MeasurableSet (DK i) := by
    change MeasurableSet (π ⁻¹' {π (k i)})
    rw [parabolicCompactQuotientFiber (X : A) K Γ hΓ]
    exact (measurable_subtype_coe.comp (continuous_mul_const (k i)⁻¹).measurable)
      (K₀).isOpen.measurableSet
  have hcell : Pairwise (Disjoint on cell) := by
    intro i i' hne
    refine Set.disjoint_left.mpr fun p hp hp' => hne (hkinj ?_)
    exact (show π p.2.2 = π (k i) from hp.2.2).symm.trans hp'.2.2
  have hC' : ((fun p : Q × (Upper × K) => (p.1, p.2.2)) ⁻¹'
      parabolicLeviCompactCell F he X hX K Γ) = ⋃ i, cell i := by
    rw [hC, preimage_iUnion]
    ext p
    simp only [mem_iUnion, mem_preimage, mem_prod, mem_univ, true_and, cell, DQ, DK, π, D]
  refine ⟨ι, k, m, hι, ?_⟩
  dsimp only
  rw [hC', Measure.restrict_iUnion hcell fun i => (hMQ i).prod (MeasurableSet.univ.prod (hMK i))]
  congr 1
  funext i
  have hQ : MeasurePreserving (rightTranslate J (m i)) (νM.restrict D) (νM.restrict (DQ i)) := by
    refine ⟨(hνM (m i)).measurable, ?_⟩
    let E := (rightTranslate J (m i)).toMeasurableEquiv
    change (νM.restrict D).map E = νM.restrict (E '' D)
    calc
      (νM.restrict D).map E = (νM.map E).restrict (E '' D) := by
        rw [E.restrict_map, preimage_image_eq _ E.injective]
      _ = _ := by rw [show νM.map E = νM from (hνM (m i)).map_eq]
  have hK := measurePreserving_parabolicCompactRightTranslate (X : A) K Γ hΓ μG (k i)
  have h := hQ.prod ((MeasurePreserving.id ν).prod hK)
  change ((νM.prod (ν.prod μK)).restrict (DQ i ×ˢ (univ ×ˢ DK i))) =
    ((νM.restrict D).prod (ν.prod μ₀)).map (parabolicMeasureCellTranslate F X K Γ hΓ (m i) (k i))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  exact h.map_eq.symm

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
