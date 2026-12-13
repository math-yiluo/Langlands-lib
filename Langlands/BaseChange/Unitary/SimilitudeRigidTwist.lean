import Langlands.BaseChange.Unitary.SimilitudeRigidNorm
import Langlands.BaseChange.Unitary.SimilitudeNormDeformation

/-! # Rigidity for the twisted adjoint action -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Group
variable {X Y : Type} [Group X] [Group Y] {r : X →* Y} {θ : X →* X} {d : ℕ}

theorem similitudeRigidAction_of_orderedNorm (u : X)
    (hp : ∀ a : X, (θ^[d]) a = a) (hr : ∀ a, r a = 1 → r (θ a) = 1)
    (ht : ∀ a, r a = 1 → a ^ d = 1 → a = 1)
    (h : SimilitudeRigidAction r (MulAut.conj (similitudeOrderedNorm θ d u)).toMonoidHom) :
    SimilitudeRigidAction r ((MulAut.conj u).toMonoidHom.comp θ) := by
  intro x hx hh
  let b := x⁻¹ * (u * θ x * u⁻¹)
  change u * θ b * u⁻¹ = b at hh
  have hb : b ∈ twistedCentralizer θ u := by
    rw [mem_twistedCentralizer, mul_assoc b⁻¹, mul_inv_eq_iff_eq_mul.mp hh,
      inv_mul_cancel_left]
  have he : twistedConj θ x u = b * u := by
    simp [b, twistedConj_apply, mul_assoc]
  let N := similitudeOrderedNorm θ d u
  have hN : x⁻¹ * (N * x * N⁻¹) = b ^ d := by
    have H := similitudeOrderedNorm_twistedConj_iterate θ d x u
    rw [he, similitudeOrderedNorm_mul_of_mem_twistedCentralizer θ d hb, hp] at H
    have heq := congrArg (· * N⁻¹) H.symm
    simpa only [N, mul_assoc, mul_inv_cancel, mul_one] using heq
  have hf : N * x * N⁻¹ = x := by
    apply h x hx
    change N * (x⁻¹ * (N * x * N⁻¹)) * N⁻¹ = x⁻¹ * (N * x * N⁻¹)
    rw [hN, mul_inv_eq_iff_eq_mul]
    exact ((commute_orderedNorm_of_mem_twistedCentralizer θ d hp hb).pow_left d).symm.eq
  rw [hf, inv_mul_cancel] at hN
  have hb₁ := ht b (by simp [b, hx, hr x hx]) hN.symm
  exact inv_mul_eq_one.mp hb₁ |>.symm

end Group

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (DualNumber F)

/-- The order of the twist kills no nonzero tangent vector in characteristic zero. -/
theorem similitudeRigidAction_twisted (f : G ≅ G) (d : ℕ) (hd : 0 < d)
    (hp : ∀ a, ((G.affinePointsTarget f.hom Q)^[d]) a = a) (u : G.affinePoints P)
    (h : SimilitudeRigidPoint (similitudeOrderedNorm (G.affinePointsTarget f.hom P) d u)) :
    SimilitudeRigidAction (Lie.reduction G (A := F))
      ((MulAut.conj (Lie.constant G u)).toMonoidHom.comp (G.affinePointsTarget f.hom Q)) := by
  apply similitudeRigidAction_of_orderedNorm _ hp
  · intro a ha
    exact (DFunLike.congr_fun (G.affinePointsTarget_naturality f.hom
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k F F))) a).trans
        (by change G.affinePointsTarget f.hom P (Lie.reduction G a) = 1
            rw [ha, map_one])
  · intro a ha he
    let x : lieKernel G F := ⟨a, ha⟩
    have hx : x ^ d = 1 := Subtype.ext he
    have hz : (d : F) • Additive.ofMul x = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← ofMul_pow, hx, ofMul_one]
    have h₀ := (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
    exact congrArg (fun y : Additive (lieKernel G F) => y.toMul.val) h₀
  · have hc (x : G.affinePoints P) : Lie.constant G (G.affinePointsTarget f.hom P x) =
        G.affinePointsTarget f.hom Q (Lie.constant G x) :=
      DFunLike.congr_fun (G.affinePointsTarget_naturality f.hom
        (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k F F))) x
    rw [← map_similitudeOrderedNorm _ _ (Lie.constant G) hc]
    exact h

end Langlands.BaseChange.Unitary
