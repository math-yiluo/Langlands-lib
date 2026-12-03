import Langlands.AbelianScheme.Tate.AdelicFramePrimeComparison
import Langlands.AbelianScheme.Tate.RestrictedProductComparison

/-! # Injectivity of prime extraction in local adelic-frame coordinates

For an adelic frame `η : 𝔸_f ⊗ V ≃ V_f(B)` of the rational Tate module of an abelian scheme
and a finite place `v` of `ℚ`, the `ℚ`-linear map `ℚ_v ⊗ V → V_p(B)` (with `p` the residue
characteristic of `v`) induced by `η` and prime extraction is injective. See
`AdelicFramePrimeInjective.md`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Langlands.AbelianScheme.Tate

open Langlands.Shimura Langlands.Shimura.PEL

local notation "Af" => Global.FiniteAdeles ℚ

/-- The finite adele of `ℚ` with entry `c` at the place `v` and `0` at every other place. -/
def finiteAdeleSingle (v : Global.FinitePlace ℚ) (c : Global.FiniteCompletion ℚ v) : Af :=
  letI := Classical.decEq (Global.FinitePlace ℚ)
  RestrictedProduct.single (fun w : Global.FinitePlace ℚ => w.adicCompletionIntegers ℚ) v c

theorem finiteAdeleSingle_apply_self (v : Global.FinitePlace ℚ)
    (c : Global.FiniteCompletion ℚ v) : finiteAdeleSingle v c v = c := by
  let := Classical.decEq (Global.FinitePlace ℚ)
  exact RestrictedProduct.single_eq_same _ v c

theorem finiteAdeleSingle_apply_of_ne {v w : Global.FinitePlace ℚ} (hne : w ≠ v)
    (c : Global.FiniteCompletion ℚ v) : finiteAdeleSingle v c w = 0 := by
  let := Classical.decEq (Global.FinitePlace ℚ)
  exact RestrictedProduct.single_eq_of_ne _ c hne

/-- Evaluation of finite adeles at a place is surjective. -/
theorem finiteEvaluation_surjective (v : Global.FinitePlace ℚ) :
    Function.Surjective (AlgebraInvolution.finiteEvaluation v) :=
  fun c => ⟨finiteAdeleSingle v c, finiteAdeleSingle_apply_self v c⟩

universe u v w
variable {S : Scheme.{u}} (B : AbelianScheme S)
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {D : Type v} [Ring D] [Algebra ℚ D]
  (i : D →ₐ[ℚ] Rationalization.End B)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

local notation "Frame" => AdelicFrame B h i (Af ⊗[ℚ] V) s

/-- Evaluation of the adelic coefficients at the place `v`. -/
abbrev frameEvaluation (v : Global.FinitePlace ℚ) :
    Af ⊗[ℚ] V →ₗ[ℚ] (Global.FiniteCompletion ℚ v) ⊗[ℚ] V :=
  TensorProduct.map (AlgebraInvolution.finiteEvaluation v).toLinearMap
    (LinearMap.id : V →ₗ[ℚ] V)

/-- Multiplying the adelic coefficients by the idempotent supported at `v` does not change the
evaluation at `v`. -/
theorem frameEvaluation_idempotent_self (v : Global.FinitePlace ℚ) (x : Af ⊗[ℚ] V) :
    frameEvaluation V v (LinearMap.rTensor V (LinearMap.mulLeft ℚ (finiteAdeleSingle v 1)) x) =
      frameEvaluation V v x := by
  change (LinearMap.rTensor V _ ∘ₗ LinearMap.rTensor V _) x = LinearMap.rTensor V _ x
  rw [← LinearMap.rTensor_comp]
  congr 2
  refine LinearMap.ext fun a => ?_
  change AlgebraInvolution.finiteEvaluation v (finiteAdeleSingle v 1 * a) =
    AlgebraInvolution.finiteEvaluation v a
  rw [map_mul]
  change finiteAdeleSingle v 1 v * _ = _
  rw [finiteAdeleSingle_apply_self, one_mul]

/-- Multiplying the adelic coefficients by the idempotent supported at `v` kills the
evaluation at every other place. -/
theorem frameEvaluation_idempotent_of_ne {v w : Global.FinitePlace ℚ} (hne : w ≠ v)
    (x : Af ⊗[ℚ] V) :
    frameEvaluation V w (LinearMap.rTensor V (LinearMap.mulLeft ℚ (finiteAdeleSingle v 1)) x) =
      0 := by
  change (LinearMap.rTensor V _ ∘ₗ LinearMap.rTensor V _) x = 0
  rw [← LinearMap.rTensor_comp]
  have hzero : (AlgebraInvolution.finiteEvaluation w).toLinearMap ∘ₗ
      LinearMap.mulLeft ℚ (finiteAdeleSingle v 1) = 0 := by
    refine LinearMap.ext fun a => ?_
    change AlgebraInvolution.finiteEvaluation w (finiteAdeleSingle v 1 * a) = 0
    rw [map_mul]
    change finiteAdeleSingle v 1 w * _ = _
    rw [finiteAdeleSingle_apply_of_ne hne, zero_mul]
  rw [hzero, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- **Injectivity of local prime extraction.** For an actual adelic frame `η` and a finite
place `v` of `ℚ`, the map `ℚ_v ⊗ V → V_p(B)` induced by `η` is injective. -/
theorem localFrameToPrime_injective (v : Global.FinitePlace ℚ) :
    letI := scalarExtensionAlgebraModule D V Af
    ∀ eta : Frame, Function.Injective (localFrameToPrime B h i V s v eta) := by
  let := scalarExtensionAlgebraModule D V Af
  intro eta
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective V
    (g := (AlgebraInvolution.finiteEvaluation v).toLinearMap) (finiteEvaluation_surjective v) z
  let x' := LinearMap.rTensor V (LinearMap.mulLeft ℚ (finiteAdeleSingle v 1)) x
  have hself : frameEvaluation V v x' = frameEvaluation V v x :=
    frameEvaluation_idempotent_self V v x
  have hprime : ∀ p : Nat.Primes,
      GroupScheme.Tate.PrimeComparison.rationalFullToPrime B.toGrp (Over.mk s) (p : ℕ)
        (eta x') = 0 := by
    intro p
    obtain ⟨w, rfl⟩ :=
      (Rat.HeightOneSpectrum.primesEquiv : Global.FinitePlace ℚ ≃ Nat.Primes).surjective p
    have heval := localFrameToPrime_evaluation B h i V s w eta x'
    change localFrameToPrime B h i V s w eta (frameEvaluation V w x') = _ at heval
    rw [← heval]
    by_cases hw : w = v
    · subst hw
      rw [hself]
      exact hz
    · rw [frameEvaluation_idempotent_of_ne V hw x, map_zero]
  have hzero : eta x' = 0 := by
    apply (GroupScheme.Tate.PrimeComparison.rationalRestrictedProductEquiv B.toGrp
      (Over.mk s)).injective
    rw [map_zero]
    ext p
    rw [GroupScheme.Tate.PrimeComparison.rationalRestrictedProductEquiv_apply]
    exact hprime p
  have hx' : x' = 0 := by
    rw [← map_zero eta] at hzero
    exact eta.injective hzero
  change frameEvaluation V v x = 0
  rw [← hself, hx', map_zero]

end Langlands.AbelianScheme.Tate
