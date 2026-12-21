import Langlands.Endoscopy.Classical.SymplecticRationalFlags

/-! # Classical Levi coordinates for a single isotropic subspace -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField

namespace Langlands.Endoscopy
universe u v

namespace EvenOrthogonal.Cuts
variable {n : ℕ} (i : Fin n)

/-- The cut at dimension `i + 1`. -/
def single : Cuts n where
  ends := {i.val + 1}
  bounds k hk := by
    obtain rfl := Finset.mem_singleton.mp hk
    exact ⟨Nat.succ_pos _, i.isLt⟩

def only : (single i).ends := ⟨i.val+1, Finset.mem_singleton_self _⟩

theorem only_eq (j : (single i).ends) : only i = j :=
  Subtype.ext (Finset.mem_singleton.mp j.2).symm

theorem last_single : (single i).last = i.val + 1 := by simp [last, single]

theorem width_single : (single i).width (only i) = i.val + 1 := by
  simp [width, only, start, single, Finset.filter_singleton]

variable (F : Type u) [Field F] [TopologicalSpace F] (H : Type v) [Group H] [TopologicalSpace H]

/-- Evaluate the family of blocks at the unique cut and retain the smaller factor. -/
def singleEquiv : ((single i).Blocks F × H) ≃ₜ*
    (GeneralLinear ((single i).width (only i)) F × H) where
  toFun x := (x.1 (only i), x.2)
  invFun x := (fun j => (only_eq i j) ▸ x.1, x.2)
  left_inv x := by
    refine Prod.ext (funext fun j => ?_) rfl
    cases only_eq i j
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_apply _).comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    refine (continuous_pi fun j => ?_).prodMk continuous_snd
    cases only_eq i j
    exact continuous_fst

end EvenOrthogonal.Cuts

namespace SelfDualBlocks
open GroupScheme GroupScheme.GeneralLinear
variable {F : Type u} [Field F] {N : ℕ}
local notation "R" => CommRingCat.of F
local notation "test" => Over.mk (𝟙 (Spec R))

theorem diagonal_points (e : Fin N → ℤ) (t : Fˣ) :
    (rationalPointsEquiv N R
      ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm t ≫
        (diagonalCocharacter (Fin N) R e).hom.hom)).val =
      Matrix.diagonal fun j => ((t ^ e j : Fˣ) : F) := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec R))).symm t
  let f := (globalSectionsEquiv R).toRingHom
  have ht : Units.map f.toMonoidHom (Gm.pointsEquiv (Spec R) test x) = t :=
    (Gm.affinePointsEquiv (𝟙 (Spec R))).apply_symm_apply t
  change (Matrix.GeneralLinearGroup.map f
    (pointsEquiv (Fin N) R test (x ≫ (diagonalCocharacter (Fin N) R e).hom.hom))).val = _
  rw [pointsEquiv_diagonalCocharacter, map_diagonalUnits, ht]
  rfl

end SelfDualBlocks

namespace SplitBC
open EvenOrthogonal.Cuts LeviBlocks CoTempered
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (b : Family) {n : ℕ} (i : Fin n)
local notation "𝕂" => K.Carrier
local notation "C" => single i

/-- Product coordinates for the stabilizer of a single isotropic subspace. -/
def singleLevi : ClassicalLevi 𝕂 (standardParabolic (b := b) K C).P where
  M := (standardParabolic (b := b) K C).M
  U := (standardParabolic (b := b) K C).N
  decomp := (standardParabolic (b := b) K C).split
  closed := (standardParabolic (b := b) K C).closed
  k := (single i).width (only i)
  pos := by rw [width_single]; exact Nat.succ_pos _
  H := points b (n - (single i).last) 𝕂
  equiv := (leviEquiv (b := b) (F := 𝕂) C).symm.trans (singleEquiv i 𝕂 _)

theorem singleLevi_rank : (singleLevi K b i).k = i.val + 1 := width_single i

theorem singleLevi_flag (g : points b n 𝕂) :
    g ∈ (standardParabolic (b := b) K C).P ↔
      (flag b n 𝕂 (i.val + 1)).map (Matrix.toLin' g.val.val) = flag b n 𝕂 (i.val + 1) := by
  rw [flagStabilizerStatement K b n C g]
  simp only [single, Finset.mem_singleton, forall_eq]

theorem singleLevi_scalar (m : (singleLevi K b i).M) (t : 𝕂ˣ)
    (hm : m.val.val.val = Matrix.diagonal fun j : Index b n =>
      ((t ^ (-cutLabel b C j) : 𝕂ˣ) : 𝕂)) :
    (singleLevi K b i).equiv m = (Langlands.GeneralLinear.scalar t, 1) := by
  have hk : key C (only i) = -1 := by simp [key, single, only, Finset.filter_singleton]
  refine Prod.ext (Units.ext ?_) (Subtype.ext (Units.ext ?_))
  · change blockMat b C m.val.val.val (only i) = Matrix.scalar _ t.val
    rw [hm]
    ext x y
    simp only [blockMat, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (blockPos_injective' (b := b) C (only i)).eq_iff, cutLabel_blockPos, hk,
      neg_neg, zpow_one, Matrix.scalar_apply]
  · change midMat b C m.val.val.val = 1
    rw [hm]
    ext x y
    simp only [midMat, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (middlePos_injective (b := b) C).eq_iff, cutLabel_middlePos,
      neg_zero, zpow_zero, Units.val_one, Matrix.one_apply]

namespace Symplectic
open GroupScheme
attribute [local instance] padic_charZero
local notation "R" => CommRingCat.of K.Carrier

theorem flag_eval (c : EvenOrthogonal.Cuts n) (t : 𝕂ˣ) :
    ((realization K n).equiv ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm t ≫
      (flagHom 𝕂 c).hom.hom)).val.val =
      Matrix.diagonal fun j : Index .sp n => ((t ^ (-cutLabel .sp c j) : 𝕂ˣ) : 𝕂) := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec R))).symm t
  change (equiv 𝕂 n (x ≫ (flagHom 𝕂 c).hom.hom)).val.val = _
  have he := label_embedding 𝕂 (cutLabel_isSelfDual (b := .sp) c)
  change flagHom 𝕂 c ≫ embedding 𝕂 n = _ at he
  rw [equiv_val, Category.assoc, ← Grp.comp_hom_hom, he]
  exact SelfDualBlocks.diagonal_points (F := 𝕂) (-cutLabel .sp c) t

theorem singleLevi_eval (m : (singleLevi K .sp i).M) (t : 𝕂ˣ)
    (hm : m.val = (realization K n).equiv ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm t ≫
      (flagHom 𝕂 C).hom.hom)) :
    (singleLevi K .sp i).equiv m = (Langlands.GeneralLinear.scalar t, 1) := by
  apply singleLevi_scalar K .sp i m t
  rw [hm, flag_eval]

end Symplectic
end SplitBC
end Langlands.Endoscopy
