import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportNorm

/-! # Transport of a bilinear pairing under an adelic tensor action -/

noncomputable section

open scoped TensorProduct NumberField
open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {p : ℕ} {S : Type} [CommRing S] [Algebra ℚ S]
local notation "Af" => PrimeToFiniteAdeles p

private theorem eval_lift (w : PrimeToFinitePlace p) (f : Af ⊗[ℚ] S →ₗ[Af] Af)
    (x : Af ⊗[ℚ] S) :
    eval p w (f x) = (((eval p w).toLinearMap.comp ((f.restrictScalars ℚ).comp
      (Algebra.TensorProduct.includeRight : S →ₐ[ℚ] Af ⊗[ℚ] S).toLinearMap)).liftBaseChange
        (FiniteCompletion ℚ w.val)) (component w x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [component_tmul, LinearMap.liftBaseChange_tmul]
    change eval p w (f (a ⊗ₜ[ℚ] b)) = eval p w a * eval p w (f (1 ⊗ₜ[ℚ] b))
    rw [show (a ⊗ₜ[ℚ] b) = a • ((1 : Af) ⊗ₜ[ℚ] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem eval_relation (w : PrimeToFinitePlace p) (f : Af ⊗[ℚ] S →ₗ[Af] Af)
    (b : S) (s : Af) (x : Af ⊗[ℚ] S)
    (h : (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b = eval p w s • component w x) :
    eval p w (f (1 ⊗ₜ[ℚ] b)) = eval p w s * eval p w (f x) := by
  rw [eval_lift, eval_lift w f x, component_tmul, map_one, h, map_smul, smul_eq_mul]

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module (PrimeToFiniteAdeles p) M] [IsScalarTower ℚ (PrimeToFiniteAdeles p) M]
  (rho : S →ₐ[ℚ] Module.End (PrimeToFiniteAdeles p) M)

/-- The extension of a rational algebra action by prime-to-p adelic linearity. -/
def action : Af ⊗[ℚ] S →ₐ[Af] Module.End Af M :=
  Algebra.TensorProduct.lift (Algebra.ofId Af (Module.End Af M)) rho (fun a b => Algebra.commutes a (rho b))

@[simp] theorem action_tmul (a : Af) (b : S) (x : M) :
    action rho (a ⊗ₜ[ℚ] b) x = a • rho b x := by
  rw [action, Algebra.TensorProduct.lift_tmul]
  rfl

/-- Change of frame induced by a tensor unit. -/
def reframe (z : (Af ⊗[ℚ] S)ˣ) : M ≃ₗ[Af] M :=
  LinearEquiv.ofLinearMap (action rho z.val) (action rho (↑z⁻¹))
    (by change action rho z.val * action rho (↑z⁻¹) = 1; rw [← map_mul, Units.mul_inv, map_one])
    (by change action rho (↑z⁻¹) * action rho z.val = 1; rw [← map_mul, Units.inv_mul, map_one])

theorem reframe_commute (z : (Af ⊗[ℚ] S)ˣ) (g : Module.End Af M)
    (hg : ∀ t x, g (rho t x) = rho t (g x)) (x : M) :
    g (reframe rho z x) = reframe rho z (g x) := by
  change g (action rho z.val x) = action rho z.val (g x)
  induction z.val using TensorProduct.inductionOn with
  | tmul a b => rw [action_tmul, action_tmul, map_smul, hg]
  | add y t hy ht => simp only [map_add, LinearMap.add_apply, hy, ht]

variable (B : M →ₗ[(PrimeToFiniteAdeles p)] M →ₗ[(PrimeToFiniteAdeles p)] (PrimeToFiniteAdeles p)) (σ : S →ₐ[ℚ] S)

private theorem adjoint_action (hadj : ∀ t x y, B (rho t x) y = B x (rho (σ t) y))
    (z : Af ⊗[ℚ] S) (x y : M) : B (action rho z x) y =
      B x (action rho (Algebra.TensorProduct.map (AlgHom.id Af Af) σ z) y) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp only [action_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_smul, LinearMap.smul_apply, hadj]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

/-- The transformed form at one component, with the adjoint acting in the second slot. -/
theorem reframe_pairing (hadj : ∀ t x y, B (rho t x) y = B x (rho (σ t) y))
    (w : PrimeToFinitePlace p) (a b : S) (s : Af) (z : (Af ⊗[ℚ] S)ˣ)
    (h : (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b = eval p w s •
      component w ((1 : Af) ⊗ₜ[ℚ] a * Algebra.TensorProduct.map (AlgHom.id Af Af) σ z.val * z.val))
    (x y : M) : eval p w (B x (rho b y)) =
      eval p w s * eval p w (B (reframe rho z x) (rho a (reframe rho z y))) := by
  let f : Af ⊗[ℚ] S →ₗ[Af] Af := (B x).comp ((LinearMap.applyₗ y).comp (action rho).toLinearMap)
  have he := eval_relation w f _ _ _ h
  let c := Algebra.TensorProduct.map (AlgHom.id Af Af) σ
  change eval p w (B x (action rho (1 ⊗ₜ[ℚ] b) y)) = eval p w s *
    eval p w (B x (action rho ((1 : Af) ⊗ₜ[ℚ] a * c z.val * z.val) y)) at he
  rw [action_tmul, one_smul, mul_comm ((1 : Af) ⊗ₜ[ℚ] a), mul_assoc, map_mul,
    Module.End.mul_apply, map_mul, Module.End.mul_apply, action_tmul, one_smul] at he
  change _ = _ * eval p w (B (action rho z.val x) (rho a (action rho z.val y)))
  rw [adjoint_action rho B σ hadj]
  exact he

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
