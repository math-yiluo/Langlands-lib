import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Group.GL.BlockRadicalEntryMeasure

/-! # Inversion coordinates on the reversed upper radical -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining MeasureTheory BlockModels

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {N : ℕ} (B : BlockShape N)

/-- A pair of coordinates in blocks `i` and `j` of the reversed shape is an inversion root of
the long permutation exactly when `i < j`. -/
theorem isInversionRoot_reverse_index_iff {i j : Fin B.length} (a : Fin (B.reverse.size i))
    (b : Fin (B.reverse.size j)) :
    IsInversionRoot B.reversePermutation.symm (B.reverse.index i a, B.reverse.index j b) ↔
      i < j := by
  have h (k : Fin B.length) (c : Fin (B.reverse.size k)) :
      B.reversePermutation.symm⁻¹ (B.reverse.index k c) = B.index k.rev c :=
    B.reversePermutation_index k c
  change B.reverse.index i a < B.reverse.index j b ∧
      B.reversePermutation.symm⁻¹ (B.reverse.index j b) <
        B.reversePermutation.symm⁻¹ (B.reverse.index i a) ↔ i < j
  rw [h, h]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact iff_of_true ⟨B.reverse.index_lt_index_of_block_lt hij a b,
      B.index_lt_index_of_block_lt (Fin.rev_lt_rev.mpr hij) b a⟩ hij
  · refine iff_of_false (fun h => ?_) (lt_irrefl i)
    exact lt_asymm ((Geometric.index_strictMono B.reverse i).lt_iff_lt.mp h.1)
      ((Geometric.index_strictMono B i.rev).lt_iff_lt.mp h.2)
  · exact iff_of_false (fun h => (B.reverse.index_lt_index_of_block_lt hji b a).not_gt h.1)
      hji.not_gt

/-- The reversed upper radical is the group `U ∩ w U⁻ w⁻¹` of the long permutation `w`. -/
theorem reverse_unipotentSubgroup_eq :
    B.reverse.unipotentSubgroup F.Carrier =
      inversionUnipotent F.Carrier B.reversePermutation.symm := by
  apply le_antisymm
  · intro g hg
    refine mem_inversionUnipotent_iff.mpr
      ⟨B.reverse.unipotentSubgroup_le_upperUnipotent hg, fun x y hxy => ?_⟩
    obtain ⟨hP, hd⟩ := (BlockShape.mem_unipotentSubgroup_iff _ _ g).mp hg
    obtain ⟨⟨i, a⟩, rfl⟩ := B.reverse.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.reverse.indexEquiv.surjective y
    have h (k : Fin B.length) (c : Fin (B.reverse.size k)) :
        B.reversePermutation (B.reverse.index k c) = B.index k.rev c :=
      B.reversePermutation_index k c
    change B.reversePermutation (B.reverse.index i a) <
      B.reversePermutation (B.reverse.index j b) at hxy
    replace hxy : B.index i.rev a < B.index j.rev b :=
      (h i a).symm.trans_lt (hxy.trans_eq (h j b))
    change g (B.reverse.index i a) (B.reverse.index j b) = 0
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hxy (B.index_lt_index_of_block_lt (Fin.rev_lt_rev.mpr hij) b a).not_gt
    · rw [hd i a b, ite_eq_right_iff]
      rintro rfl
      exact absurd hxy (lt_irrefl _)
    · exact (BlockShape.mem_parabolic_iff _ _ g).mp hP i j a b hji
  · intro g hg
    have hn {i j : Fin B.length} (a : Fin (B.reverse.size i)) (b : Fin (B.reverse.size j))
        (h : ¬i < j) :=
      inversionUnipotent_entry_eq hg (mt (isInversionRoot_reverse_index_iff B a b).mp h)
    refine (BlockShape.mem_unipotentSubgroup_iff _ _ g).mpr
      ⟨(BlockShape.mem_parabolic_iff _ _ g).mpr fun i j a b hji => ?_, fun i a b => ?_⟩
    · rw [hn a b hji.not_gt, ite_eq_right_iff]
      exact fun h => absurd h (B.reverse.index_lt_index_of_block_lt hji b a).ne'
    · rw [hn a b (lt_irrefl i)]
      simp only [(Geometric.index_strictMono B.reverse i).injective.eq_iff]

/-- Coordinates of the reversed upper radical: its entries at the inversion roots of the long
permutation. -/
def reverseCoordinates :
    B.reverse.unipotentSubgroup F.Carrier ≃ₜ
      (InversionRoot B.reversePermutation.symm → F.Carrier) :=
  (Homeomorph.setCongr (congrArg SetLike.coe (reverse_unipotentSubgroup_eq (F := F) B))).trans
    (inversionCoordinates B.reversePermutation.symm)

theorem reverseCoordinates_symm_val (X : InversionRoot B.reversePermutation.symm → F.Carrier) :
    ((reverseCoordinates B).symm X).val =
      ((inversionCoordinates B.reversePermutation.symm).symm X).val :=
  rfl

theorem reverseCoordinates_apply (g : B.reverse.unipotentSubgroup F.Carrier)
    (c : InversionRoot B.reversePermutation.symm) :
    reverseCoordinates B g c = g.val c.val.1 c.val.2 :=
  rfl

/-- The scalar positions of the reversed upper radical are the inversion roots of the long
permutation. -/
def reverseRootEquiv :
    B.reverse.RadicalPatternEntries (fun _ => True) ≃ InversionRoot B.reversePermutation.symm :=
  ({ toFun := fun q => ⟨(⟨q.1.val.val.1, q.2.1⟩, ⟨q.1.val.val.2, q.2.2⟩), q.1.val.property⟩
     invFun := fun q => ⟨⟨⟨(q.val.1.1, q.val.2.1), q.property⟩, trivial⟩, (q.val.1.2, q.val.2.2)⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } :
    B.reverse.RadicalPatternEntries (fun _ => True) ≃
      {q : B.reverse.Index × B.reverse.Index // q.1.1 < q.2.1}).trans
  ((B.reverse.indexEquiv.prodCongr B.reverse.indexEquiv).subtypeEquiv
    fun q => (isInversionRoot_reverse_index_iff B q.1.2 q.2.2).symm)

theorem reverseRootEquiv_val (ij : B.reverse.UpperPair) (a : Fin (B.reverse.size ij.val.1))
    (b : Fin (B.reverse.size ij.val.2)) :
    (reverseRootEquiv B ⟨⟨ij, trivial⟩, (a, b)⟩).val =
      (B.reverse.index ij.val.1 a, B.reverse.index ij.val.2 b) :=
  rfl

/-- Inversion coordinates grouped into the rectangular blocks of the reversed shape. -/
def reverseBlockCoordinates (X : InversionRoot B.reversePermutation.symm → F.Carrier) :
    B.reverse.RadicalCoordinates F.Carrier :=
  fun ij a b => X (reverseRootEquiv B ⟨⟨ij, trivial⟩, (a, b)⟩)

theorem radicalMatrix_reverseBlockCoordinates
    (X : InversionRoot B.reversePermutation.symm → F.Carrier) :
    B.reverse.radicalMatrix F.Carrier (reverseBlockCoordinates B X) =
      ((inversionCoordinates B.reversePermutation.symm).symm X).val := by
  refine Matrix.GeneralLinearGroup.ext fun x y => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := B.reverse.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.reverse.indexEquiv.surjective y
  change B.reverse.radicalMatrix F.Carrier _ (B.reverse.index i a) (B.reverse.index j b) =
    ((inversionCoordinates B.reversePermutation.symm).symm X).val (B.reverse.index i a)
      (B.reverse.index j b)
  rw [inversionCoordinates_symm_entry]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [B.reverse.radicalMatrix_apply_upper F.Carrier _ hij a b,
      dite_eq_left ((isInversionRoot_reverse_index_iff B a b).mpr hij)]
    rfl
  · rw [B.reverse.radicalMatrix_apply_same F.Carrier _ i a b,
      dite_eq_right (fun h => lt_irrefl i ((isInversionRoot_reverse_index_iff B a b).mp h))]
    simp only [(Geometric.index_strictMono B.reverse i).injective.eq_iff]
  · rw [B.reverse.radicalMatrix_apply_lower F.Carrier _ hji a b,
      dite_eq_right (fun h => lt_asymm hji ((isInversionRoot_reverse_index_iff B a b).mp h)),
      ite_eq_right (B.reverse.index_lt_index_of_block_lt hji b a).ne']

local instance cellCoordinatesCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

section Measure

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]

omit [BorelSpace F.Carrier] in
/-- Grouping the inversion coordinates into blocks preserves the product measure. -/
theorem measurePreserving_reverseBlockCoordinates (μ : Measure F.Carrier) [SigmaFinite μ] :
    MeasurePreserving (reverseBlockCoordinates (F := F) B)
      (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ)
      (Measure.pi (B.reverse.radicalBlockEntryMeasure F.Carrier μ)) := by
  have h₁ := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) (reverseRootEquiv B).symm
    (MeasurableEquiv.refl F.Carrier) (fun _ => MeasurePreserving.id μ)
  have h₂ := B.reverse.measurePreserving_radicalPatternCurry F.Carrier (fun _ => True) μ
  have h₃ := measurePreserving_piCongrLeft (B.reverse.radicalBlockEntryMeasure F.Carrier μ)
    (Equiv.subtypeUnivEquiv (p := fun _ : B.reverse.UpperPair => True) fun _ => trivial)
  convert h₃.comp (h₂.comp h₁) using 1
  funext X ij a b
  rfl

variable [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]

/-- The entry measure of the reversed upper radical is the product measure in inversion
coordinates. -/
theorem reverse_conjugatedRadicalMeasure_eq (μ : Measure F.Carrier) [SigmaFinite μ]
    (hU : (B.reverse.unipotentSubgroup F.Carrier).map (MulAut.conj 1).toMonoidHom =
      B.reverse.unipotentSubgroup F.Carrier) :
    B.reverse.conjugatedRadicalMeasure F.Carrier 1 _ hU μ 1 =
      (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ).map
        (reverseCoordinates B).symm := by
  let Block (ij : B.reverse.UpperPair) :=
    Matrix (Fin (B.reverse.size ij.val.1)) (Fin (B.reverse.size ij.val.2)) F.Carrier
  let (ij : B.reverse.UpperPair) : SecondCountableTopology (Block ij) :=
    inferInstanceAs (SecondCountableTopology
      (Fin (B.reverse.size ij.val.1) → Fin (B.reverse.size ij.val.2) → F.Carrier))
  have hc : Measurable (B.reverse.radicalCoordinates F.Carrier).symm :=
    (B.reverse.radicalCoordinatesHomeomorph F.Carrier).symm.continuous.measurable
  have hb := (measurePreserving_reverseBlockCoordinates B μ).measurable
  have he : Measurable (B.reverse.conjugatedRadicalEquiv F.Carrier 1 _ hU) :=
    (B.reverse.conjugatedRadicalEquiv F.Carrier 1 _ hU).continuous.measurable
  rw [BlockShape.conjugatedRadicalMeasure, BlockShape.radicalEntryMeasure,
    BlockShape.radicalCoordinateMeasure, one_smul,
    ← (measurePreserving_reverseBlockCoordinates B μ).map_eq, Measure.map_map hc hb,
    Measure.map_map he (hc.comp hb)]
  congr 1
  funext X
  apply Subtype.ext
  rw [Function.comp_apply, BlockShape.conjugatedRadicalEquiv_val, reverseCoordinates_symm_val,
    ← radicalMatrix_reverseBlockCoordinates]
  simp

/-- The measure of the Jacquet cell is the product measure in inversion coordinates. -/
theorem jacquetCell_measure_eq (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    (jacquetCell F B μ).μ =
      (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ).map
        (reverseCoordinates B).symm :=
  reverse_conjugatedRadicalMeasure_eq B μ _

theorem measurePreserving_reverseCoordinates_symm (μ : Measure F.Carrier)
    [μ.IsAddHaarMeasure] :
    MeasurePreserving (reverseCoordinates B).symm
      (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ) (jacquetCell F B μ).μ := by
  have hm : Measurable fun X : InversionRoot B.reversePermutation.symm → F.Carrier =>
      ((inversionCoordinates B.reversePermutation.symm).symm X).val :=
    (continuous_subtype_val.comp
      (inversionCoordinates B.reversePermutation.symm).symm.continuous).measurable
  exact ⟨hm.subtype_mk, (jacquetCell_measure_eq B μ).symm⟩

theorem measurePreserving_reverseCoordinates (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    MeasurePreserving (reverseCoordinates B) (jacquetCell F B μ).μ
      (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ) := by
  have : BorelSpace (B.reverse.unipotentSubgroup F.Carrier) :=
    Subtype.borelSpace (B.reverse.unipotentSubgroup F.Carrier : Set (GeneralLinear N F.Carrier))
  exact MeasurePreserving.symm (reverseCoordinates (F := F) B).symm.toMeasurableEquiv
    (measurePreserving_reverseCoordinates_symm B μ)

theorem sFinite_jacquetCell (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    SFinite (jacquetCell F B μ).μ := by
  have h₁ : SFinite (Measure.pi fun _ : InversionRoot B.reversePermutation.symm => μ) :=
    inferInstance
  rw [jacquetCell_measure_eq]
  exact MeasureTheory.Measure.instSFiniteMap _ _

/-- The point of the reversed upper radical with given coordinates at the inversion roots of a
permutation equal to the long permutation. -/
def reversePoint {w : Equiv.Perm (Fin N)} (hw : B.reversePermutation.symm = w)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (X : InversionRoot w → F.Carrier) :
    (jacquetCell F B μ).domain :=
  ⟨((inversionCoordinates w).symm X).val, by
    change _ ∈ B.reverse.unipotentSubgroup F.Carrier
    rw [reverse_unipotentSubgroup_eq, hw]
    exact ((inversionCoordinates w).symm X).2⟩

theorem reversePoint_val {w : Equiv.Perm (Fin N)} (hw : B.reversePermutation.symm = w)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (X : InversionRoot w → F.Carrier) :
    (reversePoint B hw μ X).val = ((inversionCoordinates w).symm X).val :=
  rfl

theorem measurePreserving_reversePoint {w : Equiv.Perm (Fin N)}
    (hw : B.reversePermutation.symm = w) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    MeasurePreserving (reversePoint B hw μ) (Measure.pi fun _ : InversionRoot w => μ)
      (jacquetCell F B μ).μ := by
  subst hw
  exact measurePreserving_reverseCoordinates_symm B μ

theorem continuous_reversePoint {w : Equiv.Perm (Fin N)} (hw : B.reversePermutation.symm = w)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    Continuous (reversePoint (F := F) B hw μ) :=
  (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous).subtype_mk _

end Measure

end Langlands.Endoscopy.GenericIntertwining.BlockLine
