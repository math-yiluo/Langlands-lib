import Langlands.Endoscopy.Classification.AuxiliaryLocalization
import Langlands.Endoscopy.Classification.SupplementaryFamily

/-! # The supplementary slice of the global spectral sum -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open scoped Classical
set_option autoImplicit false

universe u v w i g r o a l t p b j a' l' t' p'

namespace SupplementaryFamily
variable {G : Type*} [AddCommGroup G] (S : SupplementaryFamily G)
    {J : Type*} (A : J → S.Tuple)

/-- The indices retained when fixing the supplementary label. -/
abbrev Selected := {k : J // A k = S.label S.chosen}

/-- Keep separate indices and their original weights even when their
remaining labels coincide. -/
def retain {I U : Type*} (R : SpectralRows I U J) : SpectralRows I U (S.Selected A) where
  localLabel k := R.localLabel k.val
  aux k := R.aux k.val
  weight k := R.weight k.val

theorem extract [Fintype J] [Fintype G] (s : G) (d : ℕ) (F : G → ℂ) (V : J → ℂ)
    (global : ∀ w, (d : ℂ) * ∑ y, F y * S.value (s + y) w =
      (Fintype.card G : ℂ) * ∑ k, V k * S.trace (A k) w) :
    (d : ℂ) * ∑ y, F y * S.character (s + y) =
      (Fintype.card G : ℂ) * ∑ k : S.Selected A, V k.val := by
  obtain ⟨D, ht, hv⟩ := S.selector
  have eq : (d : ℂ) • (∑ y, F y • S.value (s + y)) =
      (Fintype.card G : ℂ) • (∑ k, V k • S.trace (A k)) := by
    funext w
    simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using global w
  have h := congrArg D eq
  simp only [map_smul, map_sum, ht, hv, smul_eq_mul] at h
  refine h.trans (congrArg (_ * ·) ?_)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => A k = S.label S.chosen)]
  have hn : ∑ k : {k : J // ¬ A k = S.label S.chosen},
      V k.val * (if A k.val = S.label S.chosen then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [ite_eq_right k.property, mul_zero]
  rw [hn, add_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [ite_eq_left k.property, mul_one]

end SupplementaryFamily

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {Z : B.Provisional x}
    {χ : AddChar (B.P x).family.Full ℂ} {G : Type b} [AddCommGroup G] [Fintype G]
    (L : AuxiliaryLocalization χ G) (U : AuxiliaryFamily.{a,l,t,p,i} (B.P x).family.Full)
    (S : SupplementaryFamily.{a',l',t',p',b} G) {J : Type j} [Fintype J]
    (A : J → S.Tuple) (R : SpectralRows (B.S.Irr (B.P x).group) U.Tuple J)

/-- Pass from all product tests to the comparison at the prescribed
character. The divisibility data concern only the selected fibre. -/
def AuxiliaryLocalization.select {d : ℕ} (hd : (S.retain A R).Admissible d)
    (hS : S.character = L.supplement)
    (T : G → B.S.Test (B.P x).group → U.Tests → ℂ)
    (factor : ∀ y f t, T y f t = Z.value (L.loc (L.shift + y)) f * U.value (L.loc (L.shift + y)) t)
    (global : ∀ f t w,
      (d : ℂ) * ∑ y, L.epsilon (L.shift + y) * T y f t * S.value (L.shift + y) w =
        (Fintype.card G : ℂ) * ∑ k, (R.weight k : ℂ) * B.S.theta (B.P x).group (R.localLabel k) f *
          U.trace (R.aux k) t * S.trace (A k) w) :
    Z.AuxiliaryComparison χ := by
  refine L.comparison U (S.retain A R) hd
    (fun y f t => T y f t * L.supplement (L.shift + y))
    (fun y f t => by rw [factor]) (fun f t => ?_)
  have h := S.extract A L.shift d (fun y => L.epsilon (L.shift + y) * T y f t)
    (fun k => (R.weight k : ℂ) * B.S.theta (B.P x).group (R.localLabel k) f *
      U.trace (R.aux k) t) (global f t)
  simp only [hS, mul_assoc] at h
  simpa only [mul_assoc, SupplementaryFamily.retain] using h

end Langlands.Endoscopy.Classification.PacketTable.Provisional
