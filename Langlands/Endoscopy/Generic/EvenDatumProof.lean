import Langlands.Endoscopy.Generic.EvenDatum
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Identifying the middle block and the pinned coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenOrthogonal.MatrixModel GeneralLinear EvenShift HarmonicAnalysis
open scoped _root_.Matrix

namespace EvenDatum
variable {F : Type} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}

theorem entry (g : evenPoints m d) (i j : Index m) :
    (evenModel m d g).val.val (coord m i) (coord m j) = g.val.val i j := by
  change Matrix.reindex (Comparison.coordEquiv m) (Comparison.coordEquiv m)
    g.val.val _ _ = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Comparison.coordEquiv_symm_coord,
    Comparison.coordEquiv_symm_coord]

private theorem bijective : Function.Bijective (evenModel m d) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [← entry, ← entry h, he]
  · intro h
    obtain ⟨g, hg⟩ := Comparison.exists_rep_eq h.property
    let A := (Units.map (LinearMap.toMatrixAlgEquiv' (R := F) (n := Index m)).toRingEquiv.toMonoidHom)
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F (Space m F)).symm g.val.val)
    have ha : A ∈ evenPoints m d := by
      refine ⟨Comparison.gram_preserved g.val, ?_⟩
      change (EvenOrthogonal.matrix g.val).det = 1
      rw [Comparison.det_matrix, MonoidHom.mem_ker.mp g.property, Units.val_one]
    exact ⟨⟨A, ha⟩, Subtype.ext hg⟩

private theorem homeo [TopologicalSpace F] [IsTopologicalRing F] :
    IsHomeomorph (evenModel m d) := by
  let e := MulEquiv.ofBijective (evenModel m d) bijective
  have he (x : points m d) (i j : Index m) :
      (e.symm x).val.val i j = x.val.val (coord m i) (coord m j) := by
    rw [← entry]
    change (e (e.symm x)).val.val _ _ = _
    rw [e.apply_symm_apply]
  suffices h : Continuous e ∧ Continuous e.symm from
    (⟨e.toEquiv, h.1, h.2⟩ : evenPoints m d ≃ₜ points m d).isHomeomorph
  constructor
  · apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_matrix fun i j => (Units.continuous_val.comp continuous_subtype_val).matrix_elem
        ((Comparison.coordEquiv m).symm i) ((Comparison.coordEquiv m).symm j)
    · exact continuous_matrix fun i j => (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem
        ((Comparison.coordEquiv m).symm i) ((Comparison.coordEquiv m).symm j)
  · apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    constructor
    · refine continuous_matrix fun i j => ?_
      change Continuous (fun x => (e.symm x).val.val i j)
      simp only [he]
      have hc : Continuous (fun x : points m d => x.val.val) :=
        Units.continuous_val.comp continuous_subtype_val
      exact hc.matrix_elem (coord m i) (coord m j)
    · refine continuous_matrix fun i j => ?_
      change Continuous (fun x => ((e.symm x)⁻¹).val.val i j)
      simp only [← map_inv, he]
      have hc : Continuous (fun x : points m d => (x.val⁻¹).val) :=
        Units.continuous_coe_inv.comp continuous_subtype_val
      exact hc.matrix_elem (coord m i) (coord m j)

private theorem upper (g : evenPoints m d) : g ∈ evenUnipotent m d ↔
    ∀ i j, position m j ≤ position m i → g.val.val i j = (1 : Matrix _ _ F) i j := by
  constructor
  · intro h i j hji
    rw [← entry, Matrix.one_apply]
    rcases hji.lt_or_eq with hlt | he
    · rw [ite_eq_right (show i ≠ j from fun e => hlt.ne (congrArg _ e.symm))]
      exact h.1 (show coord m j < coord m i from hlt)
    · have he' := Comparison.coord_injective m (show coord m j = coord m i from Fin.ext he)
      subst j
      rw [ite_eq_left rfl]
      exact h.2 _
  · intro h
    constructor
    · intro i j hji
      obtain ⟨x, rfl⟩ := (Comparison.coordEquiv m).surjective i
      obtain ⟨y, rfl⟩ := (Comparison.coordEquiv m).surjective j
      have hne : x ≠ y := fun e => hji.ne (congrArg (Comparison.coordEquiv m) e.symm)
      exact (entry g x y).trans ((h x y hji.le).trans (Matrix.one_apply_ne hne))
    · intro i
      obtain ⟨x, rfl⟩ := (Comparison.coordEquiv m).surjective i
      exact (entry g x x).trans ((h x x le_rfl).trans (Matrix.one_apply_eq _))

private theorem middle (g : evenPoints m d) (h : g ∈ evenUnipotent m d) :
    g.val.val (.inl none) (.inr none) = 0 := by
  have hu := (upper g).mp h
  have hpp : g.val.val (.inl none) (.inl none) = 1 :=
    (hu _ _ le_rfl).trans (Matrix.one_apply_eq _)
  have hqp : g.val.val (.inr none) (.inl none) = 0 :=
    (hu (.inr none) (.inl none) (Nat.le_succ m)).trans (Matrix.one_apply_ne (by simp))
  have hr (i : Fin m) : g.val.val (.inr (some i)) (.inl none) = 0 :=
    (hu (.inr (some i)) (.inl none) (by simp only [position]; omega)).trans (Matrix.one_apply_ne (by simp))
  have hs (i : Fin m) : g.val.val (.inr (some i)) (.inr none) = 0 :=
    (hu (.inr (some i)) (.inr none) (by simp only [position]; omega)).trans (Matrix.one_apply_ne (by simp))
  have e := Comparison.pull_eval g.val.val (gram m d)
    (Pi.single (.inl none) 1) (Pi.single (.inr none) 1)
  rw [g.property.1, Comparison.gram_eval, Comparison.gram_eval,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  change pairing m d (Pi.single (.inl none) 1) (Pi.single (.inr none) 1) =
    pairing m d (fun i => g.val.val i (.inl none)) (fun i => g.val.val i (.inr none)) at e
  simpa [pairing, hr, hs, hpp, hqp, Pi.single_apply] using e.symm

theorem mem (g : evenPoints m d) : g ∈ evenUnipotent m d ↔
    ∀ i j, level j ≤ level i → g.val.val i j = (1 : Matrix _ _ F) i j := by
  constructor
  · intro h i j hji
    by_cases he : position m j ≤ position m i
    · exact (upper g).mp h i j he
    rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
      simp only [position, level] at he hji <;> try omega
    exact (middle g h).trans (Matrix.one_apply_ne (by simp)).symm
  · intro h
    apply (upper g).mpr
    intro i j hji
    apply h
    rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
      simp only [position, level] at hji ⊢ <;> omega

theorem char_val [TopologicalSpace F] [IsTopologicalRing F]
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) (u : evenUnipotent m d) :
    (evenWhittaker m d ψ c u : ℂ) =
      (ψ.scale c).complex (∑ i : Fin m, u.val.val.val (left i) (next i)) := by
  let v := (evenModel m d).subgroupComap (unipotent m d) u
  change (ψ.scale c).complex (((∏ i : Fin m, coordinate d i) v).toAdd) = _
  simp only [MonoidHom.finsetProd_apply, toAdd_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : coord m (next i) =
      ⟨i.val+1, by simp only [SplitBC.size]; omega⟩ := by
    apply Fin.ext
    change position m (next i) = i.val+1
    unfold next
    split <;> simp only [position]
    omega
  rw [← entry, hn]
  rfl

end EvenDatum

open EvenDatum in
theorem evenDatum : EvenDatumStatement := by
  intro F _ _ _ _ _ m d G U Q
  have hh := homeo (m := m) (d := d)
  refine ⟨hh, UpperUnipotent.isClosed.preimage (continuous_subtype_val.comp hh.continuous),
    ?_, mem, fun _ => Iff.rfl, ?_⟩
  · change IsClosed {g : G | g.val.val.BlockTriangular (OrderDual.toDual ∘ level)}
    exact isClosed_setOfPred_blockTriangular.preimage
      (Units.continuous_val.comp continuous_subtype_val)
  intro ψ c
  refine ⟨?_, fun u => Units.ext (char_val ψ c u)⟩
  apply IsLocallyConstant.desc _ Units.val _ Units.val_injective
  have heq : Units.val ∘ evenWhittaker m d ψ c = (ψ.scale c).complex ∘
      (fun u : U => ∑ i : Fin m, u.val.val.val (left i) (next i)) :=
    funext (char_val ψ c)
  rw [heq]
  apply (isLocallyConstant_of_continuous_addChar _ (ψ.scale c).continuous_complex).comp_continuous
  have hc : Continuous (fun u : U => u.val.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact continuous_finsetSum _ (fun i _ => hc.matrix_elem (left i) (next i))

end Langlands.Endoscopy.Generic
