import Langlands.Global.HermitianTracePhase
import Langlands.Global.HermitianAdelicModulation

/-! # The diagonal lattice of Hermitian triples and its trace pairings -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Algebra
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "V" => (B × B × B)

section Extension

variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)
local notation "W" => (D × D × D)

/-- Extension of all three coordinates along the rational inclusion. -/
def frameExtension : V →+ W where
  toFun x := (1 ⊗ₜ[ℚ] x.1, 1 ⊗ₜ[ℚ] x.2.1, 1 ⊗ₜ[ℚ] x.2.2)
  map_zero' := by simp
  map_add' x y := by simp [TensorProduct.tmul_add]

/-- Right action of a rational unit after extension. -/
def extendedFrameRight (t : Bˣ) : W ≃+ W :=
  frameRightEquiv (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] D).toMonoidHom t)

theorem extendedFrameRight_apply (t : Bˣ) (x : W) :
    extendedFrameRight R t x = frameRight (1 ⊗ₜ[ℚ] t.val) x := rfl

theorem extendedFrameRight_extension (t : Bˣ) (x : V) :
    extendedFrameRight R t (frameExtension R x) = frameExtension R (frameRightEquiv t x) := by
  simp [extendedFrameRight_apply, frameExtension, frameRightEquiv, frameRight,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem framePair_extension (x y : V) :
    framePair (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (frameExtension R x) (frameExtension R y) =
      (1 : R) ⊗ₜ[ℚ] framePair σ a x y := by
  simp [framePair, frameExtension, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add]

variable [Module.Finite ℚ B]

theorem frameTracePolar_extension (x y : V) :
    frameTracePolar (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (frameExtension R x) (frameExtension R y) =
      algebraMap ℚ R (frameTracePolar σ a x y) := by
  rw [frameTracePolar, framePair_extension, framePair_extension, ← TensorProduct.tmul_add,
    regularTrace_one_tmul, frameTracePolar]

theorem frameTraceValue_extension (t : B) (x : V) :
    frameTraceValue (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (1 ⊗ₜ[ℚ] t) (frameExtension R x) =
      algebraMap ℚ R (frameTraceValue σ a t x) := by
  rw [frameTraceValue, framePair_extension, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, regularTrace_one_tmul, frameTraceValue]

end Extension

local notation "Af" => FiniteAdeles ℚ
local notation "X" => (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B)
local notation "Xf" => (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B)
local notation "Z" => (X × Xf)

/-- The diagonal map to the real and finite triples. -/
def frameDiagonal : V →+ Z := (frameExtension ℝ).prod (frameExtension Af)

/-- Rational triples as an additive subgroup of adelic triples. -/
def frameLattice (B : Type) [Ring B] [Algebra ℚ B] := (frameDiagonal (B := B)).range

theorem frameDiagonal_injective : Function.Injective (frameDiagonal (B := B)) := by
  have h := Algebra.TensorProduct.includeRight_injective (A := ℝ) (B := B) (algebraMap ℚ ℝ).injective
  intro x y he
  exact Prod.ext (h (congrArg (fun p : Z => p.1.1) he))
    (Prod.ext (h (congrArg (fun p : Z => p.1.2.1) he)) (h (congrArg (fun p : Z => p.1.2.2) he)))

/-- Rational coordinates of the diagonal subgroup. -/
def frameLatticeEquiv : V ≃+ frameLattice B :=
  AddMonoidHom.ofInjective frameDiagonal_injective

theorem frameLatticeEquiv_apply (x : V) : (frameLatticeEquiv x : Z) = frameDiagonal x := rfl

instance [Module.Finite ℚ B] : Countable (frameLattice B) := by
  let : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  exact frameLatticeEquiv.surjective.countable

/-- Simultaneous right multiplication on both components. -/
def adelicFrameRight (t : Bˣ) : Z ≃+ Z :=
  (extendedFrameRight ℝ t).prodCongr (extendedFrameRight Af t)

theorem adelicFrameRight_diagonal (t : Bˣ) (x : V) :
    adelicFrameRight t (frameDiagonal x) = frameDiagonal (frameRightEquiv t x) :=
  Prod.ext (extendedFrameRight_extension ℝ t x) (extendedFrameRight_extension Af t x)

theorem adelicFrameRight_permutes (t : Bˣ) :
    ∃ e : frameLattice B ≃ frameLattice B, ∀ γ : frameLattice B, adelicFrameRight t γ = e γ := by
  refine ⟨((frameLatticeEquiv.symm.trans (frameRightEquiv t)).trans frameLatticeEquiv).toEquiv, ?_⟩
  intro γ
  obtain ⟨x, rfl⟩ := frameLatticeEquiv.surjective γ
  simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply, frameLatticeEquiv_apply, adelicFrameRight_diagonal]

end Langlands.Global.WeilSiegel
