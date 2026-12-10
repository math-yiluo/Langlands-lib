import Langlands.Algebra.CentralSimple.UnitarySymmetricAdjoin
import Langlands.Algebra.CentralSimple.UnitaryLocalQuadratic
import Langlands.ClassFieldTheory.Global.CofiniteAdelicQuadraticNormAlgebra
import Langlands.Global.SimilitudeSecondKindCenter
import Langlands.Global.SimilitudeOrderCompletion

/-! # Integral factors for a rational hermitian twist at almost all finite places -/

noncomputable section

set_option autoImplicit false

open Filter Module
open scoped TensorProduct Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.ClassFieldTheory.Global
open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints

local notation "Af" => FiniteAdeles ℚ

private theorem evalTensor_map_right {D A : Type} [Ring D] [Ring A]
    [Algebra ℚ D] [Algebra ℚ A] (p : FinitePlace ℚ) (ϕ : D →ₐ[ℚ] A)
    (z : Af ⊗[ℚ] D) :
    evalTensor p (Algebra.TensorProduct.map (AlgHom.id Af Af) ϕ z) =
      Algebra.TensorProduct.map (AlgHom.id (FiniteCompletion ℚ p) (FiniteCompletion ℚ p)) ϕ
        (evalTensor p z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r a => rfl
  | add s t hs ht => simp only [_root_.map_add, hs, ht]

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]

local notation "Bf" => Af ⊗[ℚ] B

set_option maxHeartbeats 600000 in
private theorem exists_cofinite_hermitianFactor_tensor (σ : AlgebraInvolution ℚ B)
    (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h) :
    ∃ z : Bf, Commute z (σ.baseChange Af z) ∧
      ∀ᶠ p : FinitePlace ℚ in cofinite,
        σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z) * evalTensor p z =
          (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B) := by
  let F : Type := σ.rationalFixedCenter
  let E := RationalCenter B
  let : Algebra.IsQuadraticExtension F E := σ.isQuadraticExtension_rationalFixedCenter hσ
  let hfinite : FiniteDimensional F B := Module.Finite.of_restrictScalars_finite ℚ F B
  let A := Algebra.adjoin F ({(h : B)} : Set B)
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  let ϕ : A →ₐ[ℚ] B :=
    { toRingHom := A.val.toRingHom
      commutes' := fun r => by
        change algebraMap E B (algebraMap F E (algebraMap ℚ F r)) = algebraMap ℚ B r
        rw [← IsScalarTower.algebraMap_apply ℚ F E, ← IsScalarTower.algebraMap_apply ℚ E B] }
  let : Module.Finite ℚ A := Module.Finite.of_injective ϕ.toLinearMap (by
    change Function.Injective (fun a : A => (a : B))
    exact Subtype.val_injective)
  let τ := σ.overRationalFixedCenter
  obtain ⟨a, ha⟩ := @exists_adjoin_unit F B _ _ _ h hfinite
  let ω := UnitaryLocalQuadratic.skew F E
  let δ := UnitaryLocalQuadratic.skewSq F E
  let d := Units.map (algebraMap F A).toMonoidHom
    (Units.mk0 δ (UnitaryLocalQuadratic.skewSq_ne_zero F E))
  let lift := cofiniteAdelicQuadraticNormAlgebraLift (F := ℚ) d a
  let x := lift.1
  let y := lift.2
  have hxy := cofiniteAdelicQuadraticNormAlgebraLift_spec (F := ℚ) d a
  let norm : Af ⊗[ℚ] A := x ^ 2 - ((1 : Af) ⊗ₜ[ℚ] (d : A)) * y ^ 2
  let f : Af ⊗[ℚ] A →ₐ[Af] Bf := Algebra.TensorProduct.map (AlgHom.id Af Af) ϕ
  have hsym (t : Af ⊗[ℚ] A) : σ.baseChange Af (f t) = f t := by
    induction t using TensorProduct.inductionOn with
    | tmul r b =>
      change r ⊗ₜ[ℚ] σ (b : B) = r ⊗ₜ[ℚ] (b : B)
      rw [show σ (b : B) = (b : B) from adjoin_symm (asFirstKind τ) h hh b]
    | add t s ht hs => simp only [_root_.map_add, ht, hs]
  let c : Bf := (1 : Af) ⊗ₜ[ℚ] algebraMap E B ω
  have hc (z : Bf) : Commute c z := by
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      change ((1 : Af) ⊗ₜ[ℚ] algebraMap E B ω) * (r ⊗ₜ[ℚ] b) =
        (r ⊗ₜ[ℚ] b) * ((1 : Af) ⊗ₜ[ℚ] algebraMap E B ω)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, Algebra.commutes]
    | add z w hz hw => exact hz.add_right hw
  have hcSq : c ^ 2 = f ((1 : Af) ⊗ₜ[ℚ] (d : A)) := by
    change ((1 : Af) ⊗ₜ[ℚ] algebraMap E B ω) ^ 2 = (1 : Af) ⊗ₜ[ℚ] algebraMap F B δ
    rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← _root_.map_mul, ← pow_two,
      ← UnitaryLocalQuadratic.algebraMap_skewSq F E]
    rfl
  have hbar : σ.baseChange Af c = -c := by
    change (1 : Af) ⊗ₜ[ℚ] σ (ω : B) = -((1 : Af) ⊗ₜ[ℚ] (ω : B))
    rw [σ.apply_center_eq_conjugation hσ ω, UnitaryLocalQuadratic.conjugation_skew,
      Subring.coe_neg, TensorProduct.tmul_neg]
  let X := f x
  let Y := c * f y
  have hcomm : Commute X Y := (hc X).symm.mul_right ((Commute.all x y).map f)
  have hσXY : σ.baseChange Af (X + Y) = X - Y := by
    change σ.baseChange Af (f x + c * f y) = f x - c * f y
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_mul, hsym, hsym, hbar,
      mul_neg, sub_eq_add_neg, (hc (f y)).eq]
  have hprod : σ.baseChange Af (X + Y) * (X + Y) = f norm := by
    dsimp only [norm]
    rw [hσXY, _root_.map_sub, map_pow, _root_.map_mul, map_pow, ← hcSq]
    calc
      (X - Y) * (X + Y) = X ^ 2 - Y ^ 2 := by
        rw [mul_add, sub_mul, sub_mul, ← hcomm.eq]
        noncomm_ring
      _ = _ := by
        change f x ^ 2 - (c * f y) ^ 2 = _
        rw [(hc (f y)).mul_pow]
  refine ⟨X + Y, ?_, hxy.mono fun p hp => ?_⟩
  · rw [hσXY]
    exact ((Commute.refl X).add_left hcomm.symm).sub_right (hcomm.add_left (Commute.refl Y))
  · have hinv := σ.changeCoefficients_involution (eval p) (X + Y)
    change evalTensor p (σ.baseChange Af (X + Y)) =
      σ.baseChange (FiniteCompletion ℚ p) (evalTensor p (X + Y)) at hinv
    let fₚ : FiniteCompletion ℚ p ⊗[ℚ] A →ₐ[FiniteCompletion ℚ p] FiniteCompletion ℚ p ⊗[ℚ] B :=
      Algebra.TensorProduct.map (AlgHom.id (FiniteCompletion ℚ p) _) ϕ
    calc
      _ = evalTensor p (σ.baseChange Af (X + Y) * (X + Y)) := by
        rw [_root_.map_mul, hinv]
      _ = evalTensor p (f norm) := congrArg (evalTensor p) hprod
      _ = fₚ (evalTensor p norm) := evalTensor_map_right p ϕ norm
      _ = fₚ ((1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (a : A)) := congrArg fₚ hp
      _ = _ := by
        change (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] ((a : A) : B) = _
        rw [ha]

private theorem exists_cofinite_hermitianFactor (σ : AlgebraInvolution ℚ B)
    (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h) :
    ∃ g : Bfˣ, ∀ᶠ p : FinitePlace ℚ in cofinite,
      σ.baseChange (FiniteCompletion ℚ p) (evalTensor p (g : Bf)) * evalTensor p (g : Bf) =
        (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B) := by
  classical
  obtain ⟨z, hz, hP⟩ := exists_cofinite_hermitianFactor_tensor σ hσ h hh
  let P (p : FinitePlace ℚ) := σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z) *
    evalTensor p z = (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B)
  let w : Bf := ((1 : Af) ⊗ₜ[ℚ] (↑h⁻¹ : B)) * σ.baseChange Af z
  have hσp (p : FinitePlace ℚ) : evalTensor p (σ.baseChange Af z) =
      σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z) :=
    σ.changeCoefficients_involution (eval p) z
  have hu (p : FinitePlace ℚ) (hp : P p) : IsUnit (evalTensor p z) := by
    have hc : Commute (σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z)) (evalTensor p z) :=
      hσp p ▸ hz.symm.map (evalTensor p)
    apply (hc.isUnit_mul_iff.mp ?_).2
    rw [show σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z) * evalTensor p z = _ from hp]
    exact h.isUnit.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] _)
  have hw (p : FinitePlace ℚ) (hp : P p) : (↑((hu p hp).unit⁻¹) : _) = evalTensor p w := by
    symm
    apply (hu p hp).unit.eq_inv_of_mul_eq_one_right
    dsimp only [w]
    rw [IsUnit.unit_spec, _root_.map_mul, hσp, mul_assoc]
    rw [show σ.baseChange (FiniteCompletion ℚ p) (evalTensor p z) * evalTensor p z = _ from hp]
    change ((1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (↑h⁻¹ : B)) *
      ((1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul, ← Algebra.TensorProduct.one_def]
  let g (p : FinitePlace ℚ) : (FiniteCompletion ℚ p ⊗[ℚ] B)ˣ :=
    if hp : P p then (hu p hp).unit else 1
  let b := Module.finBasis ℚ B
  have hg : EventuallyIntegral b (fun p => (g p).val) := by
    filter_upwards [hP, eventuallyIntegral_evalTensor b z] with p hp hi
    simpa only [g, dite_eq_left (show P p from hp), IsUnit.unit_spec] using hi
  have hgInv : EventuallyIntegral b (fun p => ((g p)⁻¹).val) := by
    filter_upwards [hP, eventuallyIntegral_evalTensor b w] with p hp hi
    have he : (↑((g p)⁻¹) : _) = evalTensor p w := by
      dsimp only [g]
      rw [dite_eq_left (show P p from hp), hw p hp]
    simpa only [he] using hi
  refine ⟨unitsOfCoordinates b g hg hgInv, hP.mono fun p hp => ?_⟩
  have he := congrArg Units.val (unitsOfCoordinates_eval b g hg hgInv p)
  change evalTensor p (unitsOfCoordinates b g hg hgInv : Bf) = (g p).val at he
  rw [he, show (g p).val = evalTensor p z by
    simp only [g, dite_eq_left (show P p from hp), IsUnit.unit_spec]]
  exact hp

/-- A finite adelic unit factoring the twisting unit at almost every finite place. -/
def cofiniteHermitianTwistFactor (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (h : Bˣ) (hh : σ (h : B) = h) : Bfˣ :=
  Classical.choose (exists_cofinite_hermitianFactor σ hσ h hh)

theorem cofiniteHermitianTwistFactor_spec (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (h : Bˣ) (hh : σ (h : B) = h) :
    ∀ᶠ p : FinitePlace ℚ in cofinite,
      σ.baseChange (FiniteCompletion ℚ p) (evalTensor p (σ.cofiniteHermitianTwistFactor hσ h hh : Bf)) *
        evalTensor p (σ.cofiniteHermitianTwistFactor hσ h hh : Bf) =
          (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B) :=
  Classical.choose_spec (exists_cofinite_hermitianFactor σ hσ h hh)

/-- The twisting unit factors at almost every finite place using a unit and inverse
in the completion of a fixed rational order. -/
theorem eventually_exists_integralTwistFactor (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (h : Bˣ) (hh : σ (h : B) = h) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ p : FinitePlace ℚ in cofinite, ∃ g : (FiniteCompletion ℚ p ⊗[ℚ] B)ˣ,
      (g : FiniteCompletion ℚ p ⊗[ℚ] B) ∈ localCompletedOrder Λ p ∧
      (↑g⁻¹ : FiniteCompletion ℚ p ⊗[ℚ] B) ∈ localCompletedOrder Λ p ∧
      σ.baseChange (FiniteCompletion ℚ p) g * (g : FiniteCompletion ℚ p ⊗[ℚ] B) =
        (1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (h : B) := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  let g := σ.cofiniteHermitianTwistFactor hσ h hh
  filter_upwards [σ.cofiniteHermitianTwistFactor_spec hσ h hh,
    eventuallyIntegral_evalTensor b (g : Bf), eventuallyIntegral_evalTensor b (↑g⁻¹ : Bf)] with p hp hp₁ hp₂
  exact ⟨Units.map (evalTensor p).toMonoidHom g, (mem_localCompletedOrder hb p _).mpr hp₁,
    (mem_localCompletedOrder hb p _).mpr hp₂, hp⟩

end Langlands.Shimura.AlgebraInvolution
