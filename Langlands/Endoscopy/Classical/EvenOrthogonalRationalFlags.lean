import Langlands.Endoscopy.Classical.EvenOrthogonalRationalChart
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.Classical.SplitBCSingleCut
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Even orthogonal flag cocharacters in adapted coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme GroupScheme.GeneralLinear OuterDiagonal SelfDualBlocks
universe u
variable {F : Type u} [Field F] [CharZero F] {m r : ℕ} {d : Fˣ}
local instance : Nonempty (Coord m) := ⟨mid m⟩
local notation "N" => SplitBC.size SplitBC.Family.sp (m + 1)
local notation "R" => CommRingCat.of F
local notation "L" => GroupScheme.GeneralLinear.groupScheme (Coord m) R
local notation "gl" => rationalPointsEquiv N R

namespace Frame
variable (b : Frame m d r)

theorem closed_rep : IsClosedSubgroup b.rep := by
  let := (reductive m d).connectedSpace
  let := (reductive m d).smooth
  let := (reductive m d).isAffineHom
  let := (isConnectedReductive_generalLinear F (Coord m)).smooth
  exact HomImage.isClosedSubgroup_of_mono _

theorem rep_points (y : Over.mk (𝟙 (Spec R)) ⟶ (scheme m d).X) :
    gl (y ≫ b.rep.hom.hom) = b.B⁻¹ * gl (y ≫ (embedding m d).hom.hom) * b.B := by
  rw [rep, Grp.comp_hom_hom, ← Category.assoc, changeBasis, ← innerIso_inv_hom,
    comp_innerIso_hom, constantPoint_self, inv_inv, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply]

theorem weight_rep (e : Coord m → ℤ) (hr : ∀ i, e i.rev = -e i)
    (hm : ∀ i : Coord m, r ≤ i.val → r ≤ i.rev.val → e i = 0) :
    (CommGroupScheme.groupHom (weight N r F e b.room) ≫ b.torus) ≫ b.rep =
      diagonalCocharacter (Coord m) R e := by
  rw [Category.assoc, torus_rep, weight_diag N r F e b.room hr hm]

end Frame

variable (s : StandardFlag m d)

/-- Number of pairs on which the diagonal cocharacter is specified. -/
def flagPairs : ℕ := if s.wing.isSome then m+1 else m

/-- Keep the plane in the zero block unless the flag specifies an isotropic line there. -/
def flagFrame : Frame m d (flagPairs s) := by
  unfold flagPairs
  cases s.wing with
  | none => exact Frame.binary m d
  | some z => exact Frame.wing m z

theorem flagFrame_basis : (flagFrame s).B = basis s := by
  rcases s with ⟨c, _ | z⟩ <;> rfl

abbrev flagLabel := SplitBC.cutLabel .sp (cells s)

omit [CharZero F] in
theorem flagLabel_middle (i : Coord m) (h : flagPairs s ≤ i.val)
    (h' : flagPairs s ≤ i.rev.val) : flagLabel s i = 0 := by
  rw [Fin.val_rev] at h'
  have hl : i.val < 2 * (m+1) := i.isLt
  rcases s with ⟨c, _ | z⟩
  · change m ≤ i.val at h
    change m ≤ 2 * (m+1) - (i.val+1) at h'
    rcases show i = mid m ∨ i = mid' m from by
      by_cases he : i.val = m
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (show i.val = m+1 by omega)) with rfl | rfl
    · exact cutLabel_widen_mid c
    · exact cutLabel_widen_mid' c
  · change m+1 ≤ i.val at h
    change m+1 ≤ 2 * (m+1) - (i.val+1) at h'
    omega

/-- The cocharacter of the flag with exponents equal to the negatives of its block labels. -/
def flagHom := CommGroupScheme.groupHom
    (weight N (flagPairs s) F (-flagLabel s) (flagFrame s).room) ≫ (flagFrame s).torus

theorem flag_rep : flagHom s ≫ (flagFrame s).rep =
    diagonalCocharacter (Coord m) R (-flagLabel s) := by
  apply Frame.weight_rep
  · intro i
    exact congrArg Neg.neg (SplitBC.cutLabel_isSelfDual (b := .sp) (cells s) i)
  · intro i hi hi'
    rw [Pi.neg_apply, flagLabel_middle s i hi hi', neg_zero]

open scoped Langlands.PadicField.CanonicalLocalField
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {d₀ : K.Carrierˣ} (a : StandardFlag m d₀)
local notation "𝕂" => K.Carrier
local notation "R₀" => CommRingCat.of K.Carrier
local notation "base" => Over.mk (𝟙 (Spec R₀))

theorem flag_membership (y : base ⟶ (scheme m d₀).X) :
    let χ := flagHom a
    let g := equiv m d₀ y
    let P := standardParabolic K a
    (y ∈ (Dynamic.parabolic χ).carrier base ↔ g ∈ P.P) ∧
    (y ∈ (Dynamic.centralizer χ).carrier base ↔ g ∈ P.M) ∧
    (y ∈ (Dynamic.unipotent χ).carrier base ↔ g ∈ P.N) := by
  have hh := diagonal_membership (F := 𝕂) (SplitBC.cutLabel_monotone (b := .sp) (cells a))
    (y ≫ (flagFrame a).rep.hom.hom)
  dsimp only at hh ⊢
  rw [Frame.rep_points, flagFrame_basis, ← equiv_val] at hh
  let j := (flagFrame a).rep
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup (flagHom a) j (flagFrame a).closed_rep,
    Dynamic.centralizer_eq_comap_of_isClosedSubgroup (flagHom a) j (flagFrame a).closed_rep,
    Dynamic.unipotent_eq_comap_of_isClosedSubgroup (flagHom a) j (flagFrame a).closed_rep,
    flag_rep]
  simp only [standardParabolic, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup]
  exact hh

theorem flag_eval (t : 𝕂ˣ) :
    let g := equiv m d₀ ((Gm.affinePointsEquiv (𝟙 (Spec R₀))).symm t ≫ (flagHom a).hom.hom)
    ((basis a)⁻¹ * g.val * basis a).val =
      Matrix.diagonal fun j : Coord m => ((t ^ (-flagLabel a j) : 𝕂ˣ) : 𝕂) := by
  dsimp only
  rw [equiv_val, ← flagFrame_basis, ← Frame.rep_points, Category.assoc,
    ← Grp.comp_hom_hom, flag_rep]
  exact diagonal_points (F := 𝕂) (-flagLabel a) t

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
