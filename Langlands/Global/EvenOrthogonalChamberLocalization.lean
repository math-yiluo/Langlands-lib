import Langlands.Global.EvenOrthogonalSpecialCompact
import Langlands.Global.EvenOrthogonalSameLeviIntertwining
import Langlands.Global.SplitBCChamberLocalization
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof

/-!
# Localization of chambers of even special orthogonal groups

For flags without a wing, the two middle coordinates stay in a single block.
This makes the self-duality test on the reversed coordinate list equivalent to
the test using the permutation of the even orthogonal Gram matrix. The diagonal
square-class change preserves all the labelled block conditions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
  _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks
  _root_.Langlands.Endoscopy.GenericIntertwining
  _root_.Langlands.Endoscopy.GenericIntertwining.CellCriteria
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord pairPerm gramUnit points)

variable {m : ℕ} {c : EvenOrthogonal.Cuts m}

private theorem same_pair_block (c : EvenOrthogonal.Cuts m) (y : Coord m) :
    SplitBC.cutLabel .sp c.widen (pairPerm m y) = SplitBC.cutLabel .sp c.widen y.rev := by
  rw [EvenOrthogonal.MatrixModel.pairPerm_label, SplitBC.cutLabel_isSelfDual]

section Weights

variable {K : Type u} [Field K] [NeZero (2 : K)] {d : Kˣ} {sl : Prop}

/-- Global weights are negatives of the local labels for the widened cuts. -/
theorem isChamberWeight_iff_isChamberLabel_neg (e : Coord m → ℤ) :
    IsChamberWeight K m d sl c e ↔
      SplitBC.IsChamberLabel (b := .sp) c.widen (fun x => -e x) := by
  have hlev : (∀ x y, e x = e y ↔ ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen x =
      ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen y) ↔
      ∀ x y, -e x = -e y ↔ SplitBC.cutLabel .sp c.widen x = SplitBC.cutLabel .sp c.widen y := by
    simp only [ClassicalMatrixModel.cutWeight, neg_inj]
  constructor
  · rintro ⟨hf, hl⟩
    refine ⟨fun y => ?_, hlev.1 hl⟩
    have h := hf.1 (pairPerm m y) y (by simp [gram, gramUnit, monomial_apply])
    have heq := ((hlev.1 hl) _ _).2 (same_pair_block c y)
    show -e y.rev = - -e y
    omega
  · rintro ⟨hs, hl⟩
    refine ⟨⟨fun x y hxy => ?_, fun _ => ?_⟩, hlev.2 hl⟩
    · have hx : x = pairPerm m y := by
        by_contra h
        exact hxy (by simp [gram, gramUnit, monomial_apply, h])
      subst x
      have heq : -e (pairPerm m y) = - -e y :=
        ((hl _ _).2 (same_pair_block c y)).trans (hs y)
      exact add_eq_zero_iff_eq_neg.mpr (neg_injective heq)
    · have h := ClassicalMatrixModel.sum_eq_zero_of_isSelfDual (b := .sp) (n := m + 1) hs
      simpa only [Finset.sum_neg_distrib, neg_eq_zero] using h

theorem IsChamberWeight.isChamberLabel_neg {e : Coord m → ℤ}
    (he : IsChamberWeight K m d sl c e) :
    SplitBC.IsChamberLabel (b := .sp) c.widen (fun x => -e x) :=
  (isChamberWeight_iff_isChamberLabel_neg e).1 he

theorem isChamberWeight_neg_of_isChamberLabel {lab : Coord m → ℤ}
    (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab) :
    IsChamberWeight K m d sl c (fun x => -lab x) :=
  (isChamberWeight_iff_isChamberLabel_neg _).2 (by simpa only [neg_neg] using h)

end Weights

section Local

open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (du : F.Carrierˣ)
  {lab : Coord m → ℤ}

/-- The Levi and unipotent factors of a block upper triangular isometry of determinant
one are themselves isometries of determinant one. -/
theorem factorClosed_chamber (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab) :
    FactorClosed (points m du) (blockLeviSubgroup F.Carrier (fun x => -lab x))
      (blockUnipotentSubgroup F.Carrier (fun x => -lab x)) := by
  have hJ : IsReversing lab (gramUnit m du) :=
    monomial_isReversing _ _ fun y => ((h.2 _ _).2 (same_pair_block c y)).trans (h.1 y)
  refine factorClosed_of_fixed (SelfDualBlocks.twist (gramUnit m du)) _
    (EvenOrthogonal.MatrixModel.mem_points_iff du)
    (fun _ ha => SplitBC.twist_mem_blockLeviSubgroup_neg hJ ha)
    (fun _ hb => SplitBC.twist_mem_blockUnipotentSubgroup_neg hJ hb)
    (SplitBC.blockLeviSubgroup_inf_blockUnipotentSubgroup F.Carrier _) ?_
  intro g hg
  obtain ⟨hU, hD⟩ := (SplitBC.mem_blockUnipotentSubgroup_neg_iff lab g).1 hg
  rw [MonoidHom.mem_ker]
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_eq_one_of_isUpper hU hD]
  rfl

/-- The equal-label blocks are precisely the blocks of the standard Levi. -/
theorem labelLevi_eq (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab) :
    (blockLeviSubgroup F.Carrier (fun x => -lab x)).comap (points m du).subtype =
      (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M := by
  ext g
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one,
    SplitBC.mem_blockLeviSubgroup_neg_iff,
    mem_leviSubgroup_iff F.Carrier (SplitBC.cutLabel_monotone c.widen)]
  simp only [IsBlockDiagonal, ne_eq, h.2]

/-- A local parabolic with the standard Levi of a flag without a wing. -/
def localChamberParabolic (c : EvenOrthogonal.Cuts m) (lab : Coord m → ℤ)
    (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab) :
    LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F
      (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M where
  P := (blockParabolicSubgroup F.Carrier (fun x => -lab x)).comap (points m du).subtype
  N := (blockUnipotentSubgroup F.Carrier (fun x => -lab x)).comap (points m du).subtype
  split := labelLevi_eq F du h ▸ semidirect_comap
    (SplitBC.blockSemidirectDecomposition F.Carrier _) (factorClosed_chamber F du h)
  closed := by
    have hc : IsClosed (blockUnipotentSubgroup F.Carrier (fun x => -lab x) :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
      change IsClosed {g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier |
        ∀ i j, -lab i ≤ -lab j → (g : Matrix (Coord m) (Coord m) F.Carrier) i j =
          (1 : Matrix (Coord m) (Coord m) F.Carrier) i j}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
    exact hc.preimage continuous_subtype_val

/-- The family indexed by all labels of the widened cuts. -/
def localChamberParabolics (c : EvenOrthogonal.Cuts m) :
    Set (LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F
      (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M) :=
  {Q | ∃ lab h, Q = localChamberParabolic F du c lab h}

/-- The chamber of the original ordering recovers the given standard parabolic. -/
theorem localChamberParabolic_cutLabel (c : EvenOrthogonal.Cuts m) :
    localChamberParabolic F du c (SplitBC.cutLabel .sp c.widen)
        (SplitBC.isChamberLabel_cutLabel c.widen) =
      (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).toLevi := by
  refine LeviParabolic.ext_of_eq ?_ ?_
  · ext g
    change (g : GeneralLinear _ F.Carrier) ∈ blockParabolicSubgroup F.Carrier
        (fun x => -SplitBC.cutLabel .sp c.widen x) ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).P
    simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
      Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
    rw [basis_none, cells_none, inv_one, one_mul, mul_one,
      SplitBC.mem_blockParabolicSubgroup_neg_iff,
      mem_parabolic_iff F.Carrier (SplitBC.cutLabel_monotone c.widen)]
  · ext g
    change (g : GeneralLinear _ F.Carrier) ∈ blockUnipotentSubgroup F.Carrier
        (fun x => -SplitBC.cutLabel .sp c.widen x) ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).N
    simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
      Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
    rw [basis_none, cells_none, inv_one, one_mul, mul_one,
      SplitBC.mem_blockUnipotentSubgroup_neg_iff,
      mem_unipotentSubgroup_iff F.Carrier (SplitBC.cutLabel_monotone c.widen)]

theorem toLevi_mem_localChamberParabolics (c : EvenOrthogonal.Cuts m) :
    (EvenOrthogonal.MatrixModel.standardParabolic F
      (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).toLevi ∈ localChamberParabolics F du c :=
  ⟨_, _, (localChamberParabolic_cutLabel F du c).symm⟩

end Local

section Transport

open scoped Langlands.PadicField.CanonicalLocalField

variable {K : Type u} [Field K] [NumberField K] {d : Kˣ} (v : FinitePlace K) {p : ℕ}
  [Fact p.Prime] (F : PadicField.{u} p) (φ : F.Carrier ≃+* placeCompletion K (.inr v))
  (hφ : Continuous φ) (hφ' : Continuous φ.symm) (du a : F.Carrierˣ)
  (hd : φ ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr v)) d) {e : Coord m → ℤ}

/-- The scaled isomorphism carries the parabolic of label `-e` onto the local points
of the parabolic of weight `e`. -/
theorem scaledPointsHomeomorph_mem_chamberParabolic_iff (he : IsChamberWeight K m d True c e)
    (g : points m du) :
    scaledPointsHomeomorph (.inr v) φ hφ hφ' du a hd g ∈
        ((chamberParabolic K m d True e).affinePointsTarget
          (chamberParabolicHom K m d True e) (placeCompletion K (.inr v))).range ↔
      g ∈ (localChamberParabolic F du c (fun x => -e x) he.isChamberLabel_neg).P := by
  rw [FormIsometry.mem_range_parabolicHom_iff, affinePointsEquiv_scaledPointsHomeomorph,
    ClassicalMatrixModel.map_eq_glRingEquiv, glRingEquiv_mem_blockParabolicSubgroup_iff]
  change _ ↔ (g : GeneralLinear _ F.Carrier) ∈ blockParabolicSubgroup F.Carrier (fun x => - -e x)
  simp only [mem_blockParabolicSubgroup, neg_neg, squareScaling_conj_apply_eq_zero_iff]

/-- The same transport identifies the two unipotent radicals. -/
theorem scaledPointsHomeomorph_mem_chamberUnipotent_iff (he : IsChamberWeight K m d True c e)
    (g : points m du) :
    scaledPointsHomeomorph (.inr v) φ hφ hφ' du a hd g ∈
        ((chamberUnipotent K m d True e).affinePointsTarget
          (chamberUnipotentHom K m d True e ≫ chamberParabolicHom K m d True e)
          (placeCompletion K (.inr v))).range ↔
      g ∈ (localChamberParabolic F du c (fun x => -e x) he.isChamberLabel_neg).N := by
  rw [FormIsometry.mem_range_unipotent_iff, affinePointsEquiv_scaledPointsHomeomorph,
    ClassicalMatrixModel.map_eq_glRingEquiv, glRingEquiv_mem_blockUnipotentSubgroup_iff]
  change _ ↔ (g : GeneralLinear _ F.Carrier) ∈ blockUnipotentSubgroup F.Carrier (fun x => - -e x)
  simp only [mem_blockUnipotentSubgroup, neg_neg, squareScaling_conj_apply_eq_one_apply_iff]

end Transport

end Langlands.Global.EvenOrthogonalGroupScheme
