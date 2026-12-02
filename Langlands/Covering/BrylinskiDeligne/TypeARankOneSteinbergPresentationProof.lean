import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationStatement
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityProof
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-! # Bruhat reduction for the rank-one Steinberg presentation -/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KazhdanPatterson

universe u

namespace TypeARankOne

variable {F : Type*} [Field F]

private abbrev positiveRoot : TypeARoot 2 := TypeARoot.simple (m := 1) 0

local notation "D" => typeASteinbergData 1
local notation "Q" => TorusDefectQuotient F D
local notation "root" => TorusDefectQuotient.rootGenerator D
local notation "x" => TorusDefectQuotient.rootGenerator D positiveRoot
local notation "y" => TorusDefectQuotient.rootGenerator D positiveRoot.opposite
local notation "w" => TorusDefectQuotient.weylWord D positiveRoot
local notation "h" => TorusDefectQuotient.torusWord D positiveRoot

private theorem root_add (α : TypeARoot 2) (s t : F) :
    root α s * root α t = root α (s + t) :=
  (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations D).1 α s t

private theorem root_zero (α : TypeARoot 2) : root α (0 : F) = 1 := by
  apply mul_left_cancel (a := root α (0 : F))
  simpa only [zero_add, mul_one] using root_add α (0 : F) 0

private theorem root_neg (α : TypeARoot 2) (t : F) : root α (-t) = (root α t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [root_add, add_neg_cancel, root_zero]

private theorem weyl_neg (a : Fˣ) : w (-a) = (w a)⁻¹ :=
  SteinbergPresentationData.weylWord_neg_of_additive D _ root_add positiveRoot a

private theorem torus_mul (a b : Fˣ) : h a * h b = h (a * b) :=
  TorusDefectQuotient.rootGenerator_satisfiesTorusRelations D positiveRoot a b

private theorem torus_one : h (1 : Fˣ) = 1 := by
  change w (1 : Fˣ) * w (-1) = 1
  rw [weyl_neg, mul_inv_cancel]

private theorem weyl_eq_torus (a : Fˣ) : w a = h a * w (1 : Fˣ) := by
  change w a = w a * w (-1) * w (1 : Fˣ)
  rw [weyl_neg, inv_mul_cancel_right]

private theorem torus_negOne_square : h (-1 : Fˣ) * h (-1) = 1 := by
  rw [torus_mul, neg_mul_neg, mul_one, torus_one]

private theorem weyl_one_square : w (1 : Fˣ) * w 1 = h (-1) := by
  have he : h (-1 : Fˣ) = (w 1)⁻¹ * (w 1)⁻¹ := by
    change w (-1 : Fˣ) * w (-1) = _
    rw [weyl_neg]
  apply mul_right_cancel (b := h (-1 : Fˣ))
  rw [torus_negOne_square, he]
  group

private theorem rank_one : (typeASteinbergData 1).rank = .one := rfl

private theorem weyl_one_conj_upper (t : F) :
    w (1 : Fˣ) * x t * (w 1)⁻¹ = y (-t) := by
  have hw := SteinbergGroup.conj_weylWord_rootGenerator D rank_one positiveRoot (1 : Fˣ) t
  rw [MulAut.conj_apply] at hw
  change _ = root ((typeASteinbergData 1).opposite positiveRoot) (-t)
  simpa only [map_mul, map_inv, SteinbergPresentationData.map_weylWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator, Units.val_one, one_pow, inv_one,
    neg_one_mul] using congrArg (SteinbergGroup.toTorusDefectQuotient D) hw

private theorem torus_move_upper (a : Fˣ) (t : F) :
    h a * x t = x ((a : F) ^ 2 * t) * h a := by
  apply mul_inv_eq_iff_eq_mul.mp
  have ht := SteinbergGroup.conj_torusWord_rootGenerator D rank_one positiveRoot a t
  rw [MulAut.conj_apply] at ht
  simpa only [map_mul, map_inv, SteinbergPresentationData.map_torusWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using
    congrArg (SteinbergGroup.toTorusDefectQuotient D) ht

private theorem lower_eq_weyl (a : Fˣ) :
    y (-(a : F)⁻¹) = x (-(a : F)) * w a * x (-(a : F)) := by
  change y (-(a : F)⁻¹) =
    x (-(a : F)) * (x (a : F) * y (-(a : F)⁻¹) * x (a : F)) * x (-(a : F))
  simp only [root_neg positiveRoot]
  group

private def InBruhatCells (g : Q) : Prop :=
  (∃ (s : F) (a : Fˣ), g = x s * h a) ∨
    ∃ (s : F) (a : Fˣ) (t : F), g = x s * h a * w 1 * x t

private theorem one_inBruhatCells : InBruhatCells (1 : Q) :=
  Or.inl ⟨0, 1, by rw [root_zero, torus_one, one_mul]⟩

private theorem inBruhatCells_mul_upper {g : Q} (hg : InBruhatCells g) (u : F) :
    InBruhatCells (g * x u) := by
  rcases hg with ⟨s, a, rfl⟩ | ⟨s, a, t, rfl⟩
  · refine Or.inl ⟨s + (a : F) ^ 2 * u, a, ?_⟩
    rw [mul_assoc, torus_move_upper, ← mul_assoc, root_add]
  · exact Or.inr ⟨s, a, t + u, by rw [mul_assoc, root_add]⟩

private theorem inBruhatCells_mul_weyl {g : Q} (hg : InBruhatCells g) :
    InBruhatCells (g * w (1 : Fˣ)) := by
  rcases hg with ⟨s, a, rfl⟩ | ⟨s, a, t, rfl⟩
  · exact Or.inr ⟨s, a, 0, by rw [root_zero, mul_one]⟩
  · by_cases ht : t = 0
    · refine Or.inl ⟨s, a * (-1), ?_⟩
      rw [ht, root_zero, mul_one, mul_assoc _ (w 1), weyl_one_square, mul_assoc, torus_mul]
    · let b : Fˣ := Units.mk0 t⁻¹ (inv_ne_zero ht)
      let u : F := -(b : F)
      have hy : y (-t) = x u * w b * x u := by simpa [b, u] using lower_eq_weyl b
      have hx : x u * h (-1 : Fˣ) = h (-1) * x u := by
        simpa using (torus_move_upper (-1 : Fˣ) u).symm
      have hw : w (1 : Fˣ) * h (-1) = h (-1) * w 1 := by
        rw [← weyl_one_square, mul_assoc]
      refine Or.inr ⟨s + (a : F) ^ 2 * u, (a * b) * (-1), u, ?_⟩
      calc
        _ = (x s * h a) * (w 1 * x t * (w 1)⁻¹) * (w 1 * w 1) := by group
        _ = (x s * (h a * x u)) * h b * (w 1 * (x u * h (-1))) := by
          rw [weyl_one_conj_upper, weyl_one_square, hy, weyl_eq_torus b]
          group
        _ = (x s * x ((a : F) ^ 2 * u)) * ((h a * h b) * h (-1)) * w 1 * x u := by
          rw [torus_move_upper, hx, ← mul_assoc (w 1), hw]
          group
        _ = _ := by rw [root_add, torus_mul, torus_mul]

private theorem inBruhatCells_mul_weyl_inv {g : Q} (hg : InBruhatCells g) :
    InBruhatCells (g * (w (1 : Fˣ))⁻¹) := by
  have hfour : (w (1 : Fˣ) * w 1) * (w 1 * w 1) = 1 := by
    rw [weyl_one_square, torus_negOne_square]
  have hinv : w (1 : Fˣ) * w 1 * w 1 = (w 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rwa [mul_assoc (w 1 * w 1)]
  simpa only [mul_assoc, ← hinv] using
    inBruhatCells_mul_weyl (inBruhatCells_mul_weyl (inBruhatCells_mul_weyl hg))

/-- There are two rank-one roots, the simple root and its opposite. -/
theorem root_eq_positive_or_opposite (α : TypeARoot 2) :
    α = TypeARoot.simple (m := 1) 0 ∨ α = (TypeARoot.simple (m := 1) 0).opposite := by
  obtain ⟨⟨i, j⟩, hij⟩ := α
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact Or.inl rfl | exact Or.inr rfl

private theorem inBruhatCells_mul_root {g : Q} (hg : InBruhatCells g)
    (α : TypeARoot 2) (t : F) : InBruhatCells (g * root α t) := by
  rcases root_eq_positive_or_opposite α with rfl | rfl
  · exact inBruhatCells_mul_upper hg t
  · have hy : w (1 : Fˣ) * x (-t) * (w 1)⁻¹ = y t := by
      simpa only [neg_neg] using weyl_one_conj_upper (-t)
    simpa only [mul_assoc, hy] using
      inBruhatCells_mul_weyl_inv (inBruhatCells_mul_upper (inBruhatCells_mul_weyl hg) (-t))

private theorem inBruhatCells (g : Q) : InBruhatCells g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of : TypeARoot 2 × F → Q)) := by
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => exact one_inBruhatCells
  | mul_right g _ z hz ih =>
    obtain ⟨⟨α, t⟩, rfl⟩ := hz
    exact inBruhatCells_mul_root ih α t
  | mul_inv_cancel g _ z hz ih =>
    obtain ⟨⟨α, t⟩, rfl⟩ := hz
    change InBruhatCells (g * (root α t)⁻¹)
    rw [← root_neg]
    exact inBruhatCells_mul_root ih α (-t)

local notation "q" => typeATorusQuotientProjection 1 F

private theorem upper_matrix (t : F) : (q (x t)).1 = !![1, t; 0, 1] := by
  rw [typeATorusQuotientProjection, TorusDefectQuotient.evaluate_rootGenerator]
  change (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) t).1 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

private theorem lower_matrix (t : F) : (q (y t)).1 = !![1, 0; t, 1] := by
  rw [typeATorusQuotientProjection, TorusDefectQuotient.evaluate_rootGenerator]
  change (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) (by decide) t).1 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

private theorem weyl_matrix (a : Fˣ) : (q (w a)).1 = !![0, (a : F); -(a : F)⁻¹, 0] := by
  change (q (x (a : F) * y (-(a : F)⁻¹) * x (a : F))).1 = _
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, upper_matrix, lower_matrix]
  simp [a.ne_zero]

private theorem torus_matrix (a : Fˣ) : (q (h a)).1 = !![(a : F), 0; 0, (a : F)⁻¹] := by
  change (q (w a * w (-1))).1 = _
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, weyl_matrix]
  simp

private theorem smallCell_matrix (s : F) (a : Fˣ) :
    (q (x s * h a)).1 = !![(a : F), s * (a : F)⁻¹; 0, (a : F)⁻¹] := by
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, upper_matrix, torus_matrix]
  simp

private theorem bigCell_lowerLeft (s : F) (a : Fˣ) (t : F) :
    (q (x s * h a * w 1 * x t)).1 1 0 = -(a : F)⁻¹ := by
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    smallCell_matrix, weyl_matrix, upper_matrix, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private theorem projection_injective : Function.Injective (q : Q →* _) := by
  refine (injective_iff_map_eq_one q).mpr fun g hg ↦ ?_
  rcases inBruhatCells g with ⟨s, a, rfl⟩ | ⟨s, a, t, rfl⟩
  · have ha : (a : F) = 1 := by
      have e := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) hg
      change (q (x s * h a)).1 0 0 = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 at e
      rw [smallCell_matrix] at e
      simpa using e
    have hu : a = 1 := Units.ext ha
    subst a
    have hs : s = 0 := by
      have e := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) hg
      change (q (x s * h 1)).1 0 1 = (1 : Matrix (Fin 2) (Fin 2) F) 0 1 at e
      rw [smallCell_matrix] at e
      simpa using e
    rw [hs, root_zero, torus_one, one_mul]
  · have e := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 1 0) hg
    change (q (x s * h a * w 1 * x t)).1 1 0 = (1 : Matrix (Fin 2) (Fin 2) F) 1 0 at e
    rw [bigCell_lowerLeft] at e
    have hz : -(a : F)⁻¹ = 0 := e.trans (by simp)
    exact (neg_ne_zero.mpr (inv_ne_zero a.ne_zero) hz).elim

end TypeARankOne

/-- The torus-defect quotient of the rank-one Steinberg group presents `SL₂`. -/
theorem typeARankOneSteinbergPresentation : TypeARankOneSteinbergPresentationStatement.{u} := by
  intro F _
  refine ⟨TypeARankOne.projection_injective, ?_⟩
  intro g
  obtain ⟨z, hz⟩ := typeASteinbergProjection_surjective 1 F g
  refine ⟨SteinbergGroup.toTorusDefectQuotient (typeASteinbergData 1) z, ?_⟩
  simpa only [typeASteinbergProjection_eq_comp, MonoidHom.comp_apply] using hz

end Langlands.Covering.BrylinskiDeligne
