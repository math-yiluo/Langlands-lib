import Langlands.Endoscopy.Classical.EvenOrthogonalRationalFlags
import Langlands.Endoscopy.Classical.EvenOrthogonalSplitIwasawaProof

/-! # Even orthogonal flag cocharacters in a fixed split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme GroupScheme.GeneralLinear OuterDiagonal SelfDualBlocks
universe u
variable {F : Type u} [Field F] [CharZero F] {m r r' : ℕ} {d : Fˣ}
local instance : Nonempty (Coord m) := ⟨mid m⟩
local notation "N" => SplitBC.size SplitBC.Family.sp (m + 1)
local notation "R" => CommRingCat.of F
local notation "L" => GroupScheme.GeneralLinear.groupScheme (Coord m) R
local notation "gl" => rationalPointsEquiv N R
local notation "𝕋" => splitTorus.commGroupScheme (Spec R) (ULift (Fin (m+1)))

namespace Frame
variable (b : Frame m d r) (c : Frame m d r')

private theorem constant_B (T : Over (Spec R)) :
    pointsEquiv (Coord m) R T ((L).constantPoint ((gl).symm b.B) T) =
      Matrix.GeneralLinearGroup.map (scalarMap T) b.B := by
  rw [pointsEquiv_constantPoint]
  unfold rationalPointsEquiv
  rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  rfl

private theorem embed_eq {x : (Gm (Spec R)).toGrp ⟶ scheme m d} {e : Coord m → ℤ}
    (h : x ≫ b.rep = diagonalCocharacter (Coord m) R e) :
    x ≫ embedding m d = diagonalCocharacter (Coord m) R e ≫ b.changeBasis.hom := by
  rw [← h, rep, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem conjugates_eq {G : Type*} [Group G] (B C X Y : G)
    (h : X * (B⁻¹ * C) = B⁻¹ * C * Y) : B * X * B⁻¹ = C * Y * C⁻¹ := by
  calc
    _ = B * (X * (B⁻¹ * C)) * C⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem conjugated_points (e : Coord m → ℤ) {T : Over (Spec R)}
    (a : T ⟶ (Gm (Spec R)).X) :
    pointsEquiv (Coord m) R T (a ≫
      (diagonalCocharacter (Coord m) R e ≫ b.changeBasis.hom).hom.hom) =
    Matrix.GeneralLinearGroup.map (scalarMap T) b.B *
      diagonalUnits Γ(T.left, ⊤) e (Gm.pointsEquiv (Spec R) T a) *
      (Matrix.GeneralLinearGroup.map (scalarMap T) b.B)⁻¹ := by
  rw [Grp.comp_hom_hom, ← Category.assoc, changeBasis, comp_innerIso_hom, map_mul,
    map_mul, map_inv, constant_B, pointsEquiv_diagonalCocharacter]

set_option maxHeartbeats 800000 in
/-- Two diagonal expressions agree if the transition matrix only mixes coordinates
with equal weights. The calculation works over every test scheme. -/
theorem eq_of_transition {x y : (Gm (Spec R)).toGrp ⟶ scheme m d} {e f : Coord m → ℤ}
    (hx : x ≫ b.rep = diagonalCocharacter (Coord m) R e)
    (hy : y ≫ c.rep = diagonalCocharacter (Coord m) R f)
    (h : ∀ i j, (b.B⁻¹ * c.B).val i j ≠ 0 → e i = f j) : x = y := by
  have he : x ≫ embedding m d = y ≫ embedding m d := by
    rw [b.embed_eq hx, c.embed_eq hy]
    refine hom_ext_points fun T a => ?_
    apply (pointsEquiv (Coord m) R T).injective
    rw [conjugated_points, conjugated_points]
    apply conjugates_eq
    rw [← map_inv, ← map_mul]
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, coe_diagonalUnits, coe_diagonalUnits,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.GeneralLinearGroup.map_apply]
    by_cases hij : (b.B⁻¹ * c.B).val i j = 0
    · rw [hij, map_zero, zero_mul, mul_zero]
    · rw [h i j hij, mul_comm]
  refine hom_ext_points fun T a => ?_
  rw [← cancel_mono (embedding m d).hom.hom, Category.assoc, Category.assoc,
    ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]
end Frame

/-- Choosing the opposite square root exchanges the middle basis vectors. -/
theorem wingBasis_neg (t : F) (ht : t ≠ 0) :
    wingBasis m (-t) (neg_ne_zero.mpr ht) = wingBasis m t ht * swapMatrix m := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, swapMatrix, mul_monomial_one_apply, wingBasis_apply, wingBasis_apply,
    wingMap_apply, wingMap_apply]
  have hs (k : Coord m) : k = Equiv.swap (mid m) (mid' m) j ↔
      Equiv.swap (mid m) (mid' m) k = j := by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [← h]; simp
  simp only [Pi.single_apply, hs, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases hi : i = mid m
  · rw [ite_eq_left hi, ite_eq_left hi, add_comm]
  rw [ite_eq_right hi, ite_eq_right hi]
  by_cases hi' : i = mid' m
  · rw [ite_eq_left hi', ite_eq_left hi']
    ring
  rw [ite_eq_right hi', ite_eq_right hi', Equiv.swap_apply_of_ne_of_ne hi hi']

variable (z : {z : F // z ^ 2 = d.val}) (s : StandardFlag m d)

/-- Indices in the fixed frame `z`, expressed in the frame of the flag. -/
def wingReindex : Equiv.Perm (Coord m) :=
  match s.wing with
  | none => 1
  | some y => if y = z then 1 else Equiv.swap (mid m) (mid' m)

omit [CharZero F] in
theorem wingReindex_rev (i : Coord m) : wingReindex z s i.rev = (wingReindex z s i).rev := by
  unfold wingReindex
  cases s.wing with
  | none => rfl
  | some y =>
    dsimp only
    split
    · rfl
    · exact swap_rev i

theorem wing_transition (i j : Coord m)
    (h : ((flagFrame s).B⁻¹ * (Frame.wing m z).B).val i j ≠ 0) :
    flagLabel s i = flagLabel s (wingReindex z s j) := by
  rcases s with ⟨c, _ | y⟩
  · change ((1 : GL (Coord m) F)⁻¹ * wingBasis m z.val (wing_ne_zero z)).val i j ≠ 0 at h
    rw [inv_one, one_mul] at h
    change SplitBC.cutLabel .sp c.widen i = SplitBC.cutLabel .sp c.widen j
    have hz (k : Coord m) (hk : k.val = m ∨ k.val = m+1) :
        SplitBC.cutLabel .sp c.widen k = 0 := by
      rcases hk with hk|hk
      · rw [show k = mid m from Fin.ext hk, cutLabel_widen_mid]
      · rw [show k = mid' m from Fin.ext hk, cutLabel_widen_mid']
    rcases isMiddleBlock_wingBasis _ _ i j h with hij|⟨hi,hj⟩
    · rw [Fin.ext hij]
    · rw [hz i hi, hz j hj]
  · change ((wingBasis m y.val (wing_ne_zero y))⁻¹ *
        wingBasis m z.val (wing_ne_zero z)).val i j ≠ 0 at h
    congr 1
    by_cases hy : y = z
    · subst y
      rw [inv_mul_cancel, Units.val_one] at h
      simp only [wingReindex, ↓reduceIte, Equiv.Perm.one_apply]
      exact Classical.byContradiction fun he => h (Matrix.one_apply_ne he)
    have hneg : z.val = -y.val :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (z.property.trans y.property.symm)).resolve_left
        (fun he => hy (Subtype.ext he.symm))
    have he : wingBasis m z.val (wing_ne_zero z) = wingBasis m y.val (wing_ne_zero y) *
        swapMatrix m := by
      rw [← wingBasis_neg]
      congr 1
    rw [he, inv_mul_cancel_left, swapMatrix, monomial_apply] at h
    simp only [wingReindex, hy, ↓reduceIte]
    exact Classical.byContradiction fun hij => h (ite_eq_right hij)

/-- The lattice element for the flag in the single fixed split chart. -/
def wingWeight : cocharacterLattice 𝕋 :=
  weight N (m+1) F (fun i => -flagLabel s (wingReindex z s i)) (Frame.wing m z).room

theorem wingWeight_spec :
    flagHom s = CommGroupScheme.groupHom (wingWeight z s) ≫ (Frame.wing m z).torus := by
  refine Frame.eq_of_transition (flagFrame s) (Frame.wing m z) (flag_rep s)
    ((Frame.wing m z).weight_rep (fun i => -flagLabel s (wingReindex z s i)) ?_ ?_) ?_
  · intro i
    rw [wingReindex_rev]
    exact congrArg Neg.neg (SplitBC.cutLabel_isSelfDual (b := .sp) (cells s) _)
  · intro i hi hj
    have hl : i.val < 2 * (m+1) := i.isLt
    rw [Fin.val_rev] at hj
    change m+1 ≤ 2 * (m+1) - (i.val+1) at hj
    omega
  · exact fun i j hij => congrArg Neg.neg (wing_transition z s i j hij)

/-- Every standard flag of a split even orthogonal group factors through the
torus of either chosen isotropic completion of the common chain. -/
theorem wing_factor : ∃ w : cocharacterLattice 𝕋,
    flagHom s = CommGroupScheme.groupHom w ≫ (Frame.wing m z).torus :=
  ⟨wingWeight z s, wingWeight_spec z s⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
