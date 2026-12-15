import Langlands.AbelianScheme.RationalTateBimoduleFrame
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Centralizer of a field action of full degree -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme
open Tate.PrimeAdic (rationalEndAction Rational)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem descend_range {F X Y : Type*} [Field F] [Algebra ℚ F]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (i : X →ₗ[ℚ] Y) (z : Y) (w : F ⊗[ℚ] X) (h : i.baseChange F w = 1 ⊗ₜ[ℚ] z) :
    ∃ c, i c = z := by
  let Q := (LinearMap.range i).mkQ
  change z ∈ LinearMap.range i
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change Q z = 0
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ (Y ⧸ LinearMap.range i) (A := F) (Q z)).mp
  rw [← LinearMap.baseChange_tmul Q, ← h]
  clear h
  induction w using TensorProduct.inductionOn with
  | tmul f x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      show Q (i x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩,
      TensorProduct.tmul_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (B : AbelianScheme (Spec (.of k)))
  (ℓ : ℕ) [Fact ℓ.Prime]
local notation "pt" => Over.mk (𝟙 (Spec (.of k)))
local notation "L" => ℚ_[ℓ]
local notation "V" => Rational B (pt) ℓ
local notation "act" => rationalEndAction (pt) ℓ B

/-- The image of the unit under an endomorphism in a regular Tate frame. -/
def RationalTateBimoduleFrame.unitImage {M : Type*} [Field M] [Algebra ℚ M]
    {ρ : M →+* End0 B} (e : RationalTateBimoduleFrame B ℓ (AlgHom.id M M) ρ ρ)
    (z : End0 B) : L ⊗[ℚ] M :=
  e.frame.symm (act z (e.frame 1))

open private RationalTateBimoduleFrame.faithful from Langlands.AbelianScheme.RationalTateBimoduleFrame

/-- A field of degree twice the dimension is its own centralizer inside
rational endomorphisms. -/
theorem fullDegreeCentralizer {M : Type*} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    (ρ : M →+* End0 B) {g : ℕ} (hB : B.HasRelativeDimension g)
    (hd : Module.finrank ℚ M = 2 * g) (hℓ : (ℓ : k) ≠ 0)
    (z : End0 B) (hz : ∀ a, Commute (ρ a) z) : ∃ c, ρ c = z := by
  obtain ⟨e⟩ := RationalTateBimoduleFrame.field B ℓ ρ hB hd hℓ
  let w := e.unitImage B ℓ z
  let i := ρ.toRatAlgHom.toLinearMap
  let t := AlgHom.liftEquiv ℚ L (End0 B) (Module.End L V) (act)
  have he (y x : L ⊗[ℚ] M) : t (i.baseChange L y) (e.frame x) = e.frame (y * x) := by
    induction y using TensorProduct.inductionOn with
    | tmul f a =>
      rw [LinearMap.baseChange_tmul]
      change (f • act (ρ a)) (e.frame x) = _
      rw [LinearMap.smul_apply, e.left, ← map_smul, ← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv, add_mul, map_add]
  refine descend_range i z w ?_
  apply RationalTateBimoduleFrame.faithful B ℓ hℓ
  change t (i.baseChange L w) = t (1 ⊗ₜ[ℚ] z)
  rw [show t (1 ⊗ₜ[ℚ] z) = act z from one_smul L (act z)]
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.frame.surjective v
  rw [he]
  induction x using TensorProduct.inductionOn with
  | tmul f a =>
    have h : act (ρ a) (e.frame w) = act z (e.frame (1 ⊗ₜ[ℚ] a)) := by
      dsimp only [w, RationalTateBimoduleFrame.unitImage]
      rw [LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ((hz a).map (act)).eq,
        Module.End.mul_apply, e.left, mul_one]
    rw [e.right] at h
    rw [show f ⊗ₜ[ℚ] a = f • ((1 : L) ⊗ₜ[ℚ] a) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      mul_smul_comm, map_smul, map_smul, map_smul]
    exact congrArg (f • ·) h
  | add u v hu hv => rw [mul_add, map_add, map_add, map_add, hu, hv]

end Langlands.AbelianScheme
