import Langlands.Endoscopy.CoTempered.FlagWings
import Langlands.GroupScheme.Rational.GeneralLinearGenericCentralizer
import Langlands.GroupScheme.Rational.MinimalParabolicLineCharacter
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Matrix support of the common Weyl lift from its torus action -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open BlockOrders Reversal
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}

local notation "R₀" => CommRingCat.of F

private theorem coordinatePower (χ : (Gm (Spec (R₀))).toGrp ⟶ G) (t : Fin N → ℤ)
    (h : χ ≫ ρ = GeneralLinear.diagonalCocharacter (Fin N) (R₀) t) (l : Fin N) :
    (ρ.restrict χ).HasCoordinatePowerAction l (t l) := by
  intro S _ _ x
  rw [MatrixRepresentation.affineMatrix_restrict, ρ.affineMatrix_comp_of_diagonal χ t h,
    GeneralLinear.coe_diagonalUnits, Matrix.mulVec_single_one]
  ext i
  rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, Pi.single_apply]
  split
  · subst i
    rw [smul_eq_mul,mul_one]
    rfl
  · rw [smul_zero]

variable (B : FlagTorus a j labels ρ) (e : Fin k → ℝ)

def grading (c d : ℤ) : cocharacterLattice A :=
  ∑ i, FlagRanks.linearValues labels e c d i • B.axis i

def scale (c d : ℤ) : (Gm (Spec (R₀))).toGrp ⟶ G :=
  CommGroupScheme.groupHom (B.grading e c d) ≫ a ≫ j

local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

theorem diagonal_scale (c d : ℤ) :
    B.scale e c d ≫ ρ = GeneralLinear.diagonalCocharacter (Fin N) (R₀)
      (fun i => -(c * coarse x₀ i + d * a₀ i)) := by
  have hs : (fun i : Fin N => splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin N))
      (B.grading e c d ≫ B.f) (ULift.up i)) = (fun i => -(c * coarse x₀ i + d * a₀ i)) := by
    funext i
    rw [← matrixWeight_pair]
    simp only [grading, map_sum, map_zsmul, B.pairs, zsmul_eq_mul, Int.cast_id]
    exact FlagRanks.values_pair labels e c d i
  rw [scale, Category.assoc, B.diag, ← hs]
  exact GeneralLinear.cocharacter_comp_eq_diagonalCocharacter_of_diagonal_points F
    (GeneralLinear.diagonalTorus (Fin N) (R₀))
    (fun _ t => GeneralLinear.pointsEquiv_diagonalTorus_val t) (B.grading e c d ≫ B.f)

theorem diagonal_wings :
    B.scale e 0 1 ≫ ρ = GeneralLinear.diagonalCocharacter (Fin N) (R₀) (-wings labels) := by
  simpa only [zero_mul,zero_add,one_mul,Pi.neg_def] using B.diagonal_scale e 0 1

theorem diagonal_direction {s : Fin N → ℤ} (r : FlagRanks labels s) :
    (CommGroupScheme.groupHom (B.direction r) ≫ a ≫ j) ≫ ρ =
      GeneralLinear.diagonalCocharacter (Fin N) (R₀) (-s) := by
  have hs : (fun i : Fin N => splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin N))
      (B.direction r ≫ B.f) (ULift.up i)) = -s := by
    funext i
    rw [← matrixWeight_pair, B.direction_pair]
    rfl
  rw [Category.assoc, B.diag, ← hs]
  exact GeneralLinear.cocharacter_comp_eq_diagonalCocharacter_of_diagonal_points F
    (GeneralLinear.diagonalTorus (Fin N) (R₀))
    (fun _ t => GeneralLinear.pointsEquiv_diagonalTorus_val t) (B.direction r ≫ B.f)

namespace Frame
variable {B} (D : Frame B)

theorem grading_action (c d : ℤ) :
    B.grading e c d ≫ D.θ = B.grading e c (-d) := by
  change RealTorusSpace.cocharacterMapInt D.θ (B.grading e c d) = _
  have h (i) : RealTorusSpace.cocharacterMapInt D.θ (B.axis i) = axes B.axis i := D.action i
  simp only [grading,map_sum,map_zsmul,h]
  rw [← Reversal.linearValues, ← sum_axes (axes (FlagRanks.linearValues labels e c d)) B.axis,
    axes_axes]

theorem scale_action (c d : ℤ) :
    B.scale e c d ≫ (G.innerIso D.g).hom = B.scale e c (-d) := by
  rw [scale,scale,Category.assoc,Category.assoc,← D.hi,← Category.assoc a,← D.torus,
    Category.assoc,← D.grading_action e c d]
  rfl

theorem scale_inverse (c d : ℤ) :
    B.scale e c d ≫ (G.innerIso D.g⁻¹).hom = B.scale e c (-d) := by
  rw [G.innerIso_inv_hom, ← cancel_mono (G.innerIso D.g).hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, D.scale_action e c (-d), neg_neg]

end Frame

theorem support_of_scale (g : rationalPoints G)
    (hg : ∀ c d, B.scale e c d ≫ (G.innerIso g).hom = B.scale e c (-d))
    (i l : Fin N) (hn : (ρ.rationalMatrix g).val i l ≠ 0) :
    -(a₀ i) = a₀ l ∧ x₀ i = x₀ l := by
  have h (c d : ℤ) :
      -(c * coarse x₀ i + -d * a₀ i) = -(c * coarse x₀ l + d * a₀ l) := by
    by_contra hne
    exact hn (ρ.rationalMatrix_entry_eq_zero_of_conj_powerAction
      (B.scale e c (-d)) (B.scale e c d) _ (B.diagonal_scale e c (-d)) (hg c d) l _
      (coordinatePower _ _ (B.diagonal_scale e c d) l) (b := i) hne)
  have ha := h 0 1
  have hb := h 1 0
  simp only [zero_mul,one_mul,neg_mul,neg_zero,zero_add,add_zero,neg_neg] at ha hb
  have he := neg_inj.mp hb
  exact ⟨neg_eq_iff_eq_neg.mpr ha,
    le_antisymm ((coarse_le x₀ l i).mp he.ge) ((coarse_le x₀ i l).mp he.le)⟩

namespace Frame
variable {B} (D : Frame B)

/-- Nonzero entries of the representative exchange the two wings
without changing the unshifted exponent. -/
theorem support (i l : Fin N) (hn : (ρ.rationalMatrix D.g).val i l ≠ 0) :
    -(a₀ i) = a₀ l ∧ x₀ i = x₀ l :=
  B.support_of_scale e D.g (D.scale_action e) i l hn

theorem support_inv (i l : Fin N) (hn : ((ρ.rationalMatrix D.g)⁻¹).val i l ≠ 0) :
    a₀ i = -(a₀ l) ∧ x₀ i = x₀ l := by
  rw [← map_inv] at hn
  have h := B.support_of_scale e D.g⁻¹ (D.scale_inverse e) i l hn
  exact ⟨neg_eq_iff_eq_neg.mp h.1,h.2⟩

end Frame
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
