import Langlands.Endoscopy.Classification.AuxiliaryIsolation

/-! # Localization of a weighted component comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open scoped Classical
set_option autoImplicit false

universe u v w i g r o a l t p b j

/-- A global component group mapping onto the full local quotient. The
supplementary coefficient includes all fixed places outside the varying tests. -/
structure AuxiliaryLocalization {H : Type*} [AddCommGroup H] (χ : AddChar H ℂ)
    (G : Type b) [AddCommGroup G] where
  loc : G →+ H
  onto : Function.Surjective loc
  shift : G
  epsilon : AddChar G ℂ
  supplement : AddChar G ℂ
  prescribe : ∀ y, supplement y = epsilon (-y) * χ (-loc y)

namespace AuxiliaryLocalization
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {χ : AddChar H ℂ} (L : AuxiliaryLocalization χ G)

theorem cancel (y : G) : L.epsilon y * L.supplement y = χ (-L.loc y) := by
  rw [L.prescribe, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul]

/-- Cross-multiplied equality of the averages, allowing a kernel in localization. -/
theorem average [Fintype G] [Fintype H] (F : H → ℂ) :
    (Fintype.card G : ℂ) * ∑ b, F b =
      (Fintype.card H : ℂ) * ∑ y, F (L.loc (L.shift + y)) := by
  have left (y : G) : ∑ b, F b = ∑ b, F (L.loc (L.shift + y) + b) :=
    (Equiv.sum_comp (Equiv.addLeft (L.loc (L.shift + y))) F).symm
  have right (b : H) : ∑ y, F (L.loc (L.shift + y) + b) =
      ∑ y, F (L.loc (L.shift + y)) := by
    obtain ⟨z,rfl⟩ := L.onto b
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => ?_
    simp only [Equiv.coe_addRight, ← map_add, add_assoc]
  calc
    _ = ∑ _ : G, ∑ b, F b := by simp
    _ = ∑ y : G, ∑ b, F (L.loc (L.shift + y) + b) := Finset.sum_congr rfl fun y _ => left y
    _ = ∑ _ : H, ∑ y, F (L.loc (L.shift + y)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => right b
    _ = _ := by simp

end AuxiliaryLocalization

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {Z : B.Provisional x}
    {χ : AddChar (B.P x).family.Full ℂ} {G : Type b} [AddCommGroup G] [Fintype G]
    (L : AuxiliaryLocalization χ G) (U : AuxiliaryFamily.{a,l,t,p,i} (B.P x).family.Full)
    {J : Type j} [Fintype J] (R : SpectralRows (B.S.Irr (B.P x).group) U.Tuple J)

/-- The endoscopic terms are indexed before the Arthur translation. Their
factorization and the spectral identity are separate inputs. -/
def AuxiliaryLocalization.comparison {d : ℕ} (hd : R.Admissible d)
    (T : G → B.S.Test (B.P x).group → U.Tests → ℂ)
    (factor : ∀ y f t, T y f t = Z.value (L.loc (L.shift + y)) f *
      U.value (L.loc (L.shift + y)) t * L.supplement (L.shift + y))
    (global : ∀ f t,
      (d : ℂ) * ∑ y, L.epsilon (L.shift + y) * T y f t =
        (Fintype.card G : ℂ) * ∑ k, (R.weight k : ℂ) *
          B.S.theta (B.P x).group (R.localLabel k) f * U.trace (R.aux k) t) :
    Z.AuxiliaryComparison χ where
  away := U
  J := J
  rows := R
  factor := d
  admissible := hd
  compare := by
    let _ := Fintype.ofFinite (B.P x).family.Full
    intro f t
    let F := fun b => χ (-b) * Z.value b f * U.value b t
    have e (y : G) : F (L.loc (L.shift + y)) = L.epsilon (L.shift + y) * T y f t := by
      dsimp only [F]
      rw [factor, ← L.cancel]
      ac_rfl
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card G : ℂ) ≠ 0)
    change _ * ((d : ℂ) * ∑ b, F b) = _
    rw [mul_left_comm, L.average F, mul_left_comm (d : ℂ)]
    simp only [e, global]
    exact mul_left_comm _ _ _

end Langlands.Endoscopy.Classification.PacketTable.Provisional
