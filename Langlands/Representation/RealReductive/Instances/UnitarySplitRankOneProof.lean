import Langlands.Representation.RealReductive.Instances.SplitRankOneLinearAlgebra
import Langlands.Representation.RealReductive.Instances.UnitarySplitRankOne

/-! # The split-rank bound for unitary groups -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura

local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

private theorem unitary_lie_add_adjoint {n p : ℕ} {X : 𝕄 n}
    (hX : X ∈ (unitaryGroup n p).lieAlgebra) :
    X + (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p) X = 0 := by
  let σ : AlgebraInvolution ℝ (𝕄 n) :=
    AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p
  let := moduleNormedRing (𝕄 n)
  let := moduleNormedAlgebra (𝕄 n)
  have := moduleNormedRing_completeSpace (𝕄 n)
  have hcurve (t : ℝ) :
      NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X) = 1 := by
    obtain ⟨g, hg⟩ := ((unitaryGroup n p).mem_lieAlgebra.mp hX) t
    change ((g : (𝕄 n)ˣ) : 𝕄 n) = NormedSpace.exp (t • X) at hg
    have h := (σ.mem_unitary_iff (g : (𝕄 n)ˣ)).mp g.2
    rwa [hg, involution_apply_exp, σ.apply_smul] at h
  have hd (Y : 𝕄 n) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const Y (0 : ℝ)
  have hprod : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X)) (X + σ X) 0 := by
    simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
      (hd X).mul (hd (σ X))
  rw [funext hcurve] at hprod
  exact hprod.unique (hasDerivAt_const (0 : ℝ) (1 : 𝕄 n))

/-- The unitary group has split rank at most one if either signature index is at most one. -/
theorem unitarySplitRankOne : UnitarySplitRankOneStatement := by
  intro n p hp 𝔥 h𝔥 _
  let R := unitaryGroup n p
  let S : Submodule ℝ R.lieAlgebra := 𝔥.toSubmodule ⊓ R.pSpace
  let f : S →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X => (X.1 : 𝕄 n) ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    funext u
    cases u
    exact h
  have hdim : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    apply finrank_le_one_of_commuting_signature hp
    · rintro _ ⟨X, rfl⟩
      have hH : (f X).IsHermitian := congrFun (R.mem_pSpace.mp X.2.2) ()
      have hσ := congrFun (unitary_lie_add_adjoint X.1.2) ()
      change f X + signatureMatrix n p * star (f X) * signatureMatrix n p = 0 at hσ
      rw [show star (f X) = f X from hH] at hσ
      exact ⟨hH, hσ⟩
    · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      exact congrFun (R.commute_of_mem_cartan_of_mem_pSpace h𝔥 X.2.1 X.2.2 Y.2.1).eq ()
  rw [LinearMap.finrank_range_of_inj hf] at hdim
  exact (Nat.sub_le _ _).trans hdim

end Langlands.RealReductive
