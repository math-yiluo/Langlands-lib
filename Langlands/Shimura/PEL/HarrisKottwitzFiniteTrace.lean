import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Representation.FunctionAction
import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Analysis.Meromorphic.FiniteDimensionalValues
import Langlands.Analysis.OperatorTraceFiniteCompression
import Mathlib.MeasureTheory.Group.Integral

/-! # Trace class for left-finite Harris test functions -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.FunctionAction Langlands.FiniteVectors

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "Λ" => functionRepresentation K G

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (f : TestFunction D.rationalInvolution χ)

private theorem scalarPoint_normalized_mul (a : G) (t : G₁) :
    ((normalized σ a * t : G₁) : G) =
      scalarPoint σ ((scale σ a)⁻¹) * (a * t.val) := by
  change ((scalarPoint σ (scale σ a))⁻¹ * a) * t.val = _
  rw [map_inv, mul_assoc]

private theorem inv_mul_eq_scalarPoint_normalized (a : G) (t : G₁) :
    a⁻¹ * t.val = scalarPoint σ ((scale σ a)⁻¹) * (((normalized σ a)⁻¹ * t : G₁) : G) := by
  have ha := scalarPoint_mul_normalized σ a
  let z := scalarCentral σ ((scale σ a)⁻¹)
  have hz : Commute ((normalized σ a).val)⁻¹ (z : G) :=
    Subgroup.mem_center_iff.mp z.property _
  calc
    a⁻¹ * t.val = ((scalarPoint σ (scale σ a) * (normalized σ a).val)⁻¹) * t.val := by rw [ha]
    _ = ((normalized σ a).val)⁻¹ * (z : G) * t.val := by
      rw [mul_inv_rev, ← (_root_.map_inv (scalarPoint σ) (scale σ a))] <;> rfl
    _ = _ := by rw [hz.eq, mul_assoc] <;> rfl

private theorem compactSupport_leftTranslate (a : G) :
    HasCompactSupport (fun t : G₁ =>
      f.toFun (a⁻¹ * t.val)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let r : positiveRealScalars := ⟨scale σ a, scale_mem_positiveRealScalars σ a⟩
  have he (t : G₁) :
      f.toFun (a⁻¹ * t.val) =
        (χ (scalarCentral σ (r⁻¹ : positiveRealScalars).val) : ℂ) •
          f.toFun ((Homeomorph.mulLeft (normalized σ a)⁻¹ t : G₁) : G) := by
    rw [inv_mul_eq_scalarPoint_normalized D, smul_eq_mul]
    exact f.equivariant r⁻¹ _
  rw [funext he]
  refine (f.compact.comp_homeomorph (Homeomorph.mulLeft (normalized σ a)⁻¹)).mono ?_
  intro t ht
  simp only [Function.mem_support, Function.comp_apply, smul_eq_mul] at ht ⊢
  exact right_ne_zero_of_mul ht

private theorem continuous_finiteTranslate (S : Subrepresentation Λ)
    [FiniteDimensional ℂ S.toSubmodule]
    (hS : ∀ v : S.toSubmodule, Continuous (v : G → ℂ))
    (v : S.toSubmodule) (ℓ : S.toSubmodule →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (S.toRepresentation k v) := by
  let : Module.Finite ℚ A := D.finite_rat
  let b := Module.finBasis ℂ S.toSubmodule
  have hb : LinearIndependent ℂ (fun i => (b i : G → ℂ)) :=
    b.linearIndependent.map' S.toSubmodule.subtype (Submodule.ker_subtype _)
  obtain ⟨Q, hQ⟩ := Langlands.Analysis.Meromorphic.exists_continuousLinearMap_leftInverse
    (fun i => (b i : G → ℂ)) hb
  have hcoord (x : S.toSubmodule) : Q (x : G → ℂ) = b.equivFun x := by
    have hsum := congrArg S.toSubmodule.subtype (b.sum_equivFun x)
    simp only [_root_.map_sum, map_smul, Submodule.subtype_apply] at hsum
    rw [← hsum]
    exact hQ (b.equivFun x)
  let l := (ℓ.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap
  have he (k : K) :
      ℓ (S.toRepresentation k v) = l (Q (S.toRepresentation k v : G → ℂ)) := by
    rw [hcoord]
    simp [l]
  rw [funext he]
  apply l.continuous.comp (Q.continuous.comp _)
  exact continuous_pi fun g =>
    (hS v).comp ((continuous_subtype_val.comp continuous_inv).mul continuous_const)

variable (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure (normOne D.rationalInvolution))
  [IsHaarMeasure μ]

private theorem integral_leftTranslate (a : G) (v : G → ℂ)
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (hv : ∀ (r : positiveRealScalars) (y : G),
      v (scalarPoint σ r.val * y) = (χ (scalarCentral σ r.val) : ℂ) * v y)
    (x : P.Space) (hx : Integrable (fun g : G₁ => v g.val • P.action g.val x) μ) :
    (∫ g : G₁, v (a⁻¹ * g.val) • P.action g.val x ∂μ) =
      P.action a (∫ g : G₁, v g.val • P.action g.val x ∂μ) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let b := normalized σ a
  let r : positiveRealScalars := ⟨scale σ a, scale_mem_positiveRealScalars σ a⟩
  let z := scalarCentral σ (r⁻¹ : positiveRealScalars).val
  rw [← integral_mul_left_eq_self (fun g : G₁ => v (a⁻¹ * g.val) • P.action g.val x) b,
    ← ContinuousLinearMap.integral_comp_comm _ hx]
  apply integral_congr_ae
  filter_upwards with g
  change v (a⁻¹ * ((b * g : G₁) : G)) • P.action ((b * g : G₁) : G) x =
    P.action a (v g.val • P.action g.val x)
  rw [scalarPoint_normalized_mul D]
  have hz : Commute a⁻¹ (z : G) := Subgroup.mem_center_iff.mp z.property _
  have harg : a⁻¹ * ((z : G) * (a * g.val)) = (z : G) * g.val := by
    rw [← mul_assoc, hz.eq, mul_assoc, inv_mul_cancel_left]
  change v (a⁻¹ * ((z : G) * (a * g.val))) • P.action ((z : G) * (a * g.val)) x = _
  rw [harg, show v ((z : G) * g.val) = (χ z : ℂ) * v g.val from hv r⁻¹ g.val,
    map_mul, map_mul, map_smul]
  change ((χ z : ℂ) * v g.val) • P.action z.val (P.action a (P.action g.val x)) = _
  rw [show P.action z.val (P.action a (P.action g.val x)) =
    ((χ⁻¹ z : ℂˣ) : ℂ) • P.action a (P.action g.val x) from hχ z _]
  rw [smul_smul]
  congr 1
  exact (mul_assoc (χ z : ℂ) _ _).trans (by
    rw [mul_comm (v g.val), ← mul_assoc]
    simp)

/-- In an admissible representation with the inverse central character, a
Harris test with finite-dimensional span under left translation by `K_∞`
acts by a finite-rank, hence trace-class, operator. -/
theorem isTraceClass_integratedTestFunction_of_isFiniteVector
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (hf : IsFiniteVector Λ f.toFun) :
    IsTraceClass (P.integratedTestFunction μ f) := by
  let : Module.Finite ℚ A := D.finite_rat
  let S := orbitSubrepresentation Λ f.toFun
  let : FiniteDimensional ℂ S.toSubmodule := hf
  let f₀ : S.toSubmodule := ⟨f.toFun, self_mem_orbitSpan _ _⟩
  have hS' : ∀ v ∈ orbitSpan Λ f.toFun, Continuous v ∧
      HasCompactSupport (fun g : G₁ => v g.val) ∧
      ∀ (r : positiveRealScalars) (y : G),
        v (scalarPoint σ r.val * y) = (χ (scalarCentral σ r.val) : ℂ) * v y := by
    intro v h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      change Continuous (fun g : G => f.toFun (k.val⁻¹ * g)) ∧ _ ∧ _
      refine ⟨(continuous_of_isSmoothReal σ f.smooth).comp (continuous_const.mul continuous_id),
        compactSupport_leftTranslate D f k.val, fun r y => ?_⟩
      change f.toFun (k.val⁻¹ * (scalarPoint σ r.val * y)) =
        (χ (scalarCentral σ r.val) : ℂ) * f.toFun (k.val⁻¹ * y)
      rw [← mul_assoc, show (k.val)⁻¹ * scalarPoint σ r.val = scalarPoint σ r.val * (k.val)⁻¹ from
        Subgroup.mem_center_iff.mp (scalarCentral σ r.val).property k.val⁻¹, mul_assoc]
      exact f.equivariant r _
    | zero => exact ⟨continuous_zero, HasCompactSupport.zero, fun r y => by simp⟩
    | add a b _ _ ha hb =>
      refine ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, fun r y => ?_⟩
      simp only [Pi.add_apply, ha.2.2, hb.2.2, mul_add]
    | smul c a _ ha =>
      refine ⟨continuous_const.smul ha.1, ha.2.1.smul_left, fun r y => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ha.2.2]
      ring
  have hS (v : S.toSubmodule) : Continuous (v : G → ℂ) ∧
      HasCompactSupport (fun g : G₁ => (v : G → ℂ) g.val) ∧
      ∀ (r : positiveRealScalars) (y : G),
        (v : G → ℂ) (scalarPoint σ r.val * y) =
          (χ (scalarCentral σ r.val) : ℂ) * (v : G → ℂ) y :=
    hS' v.val v.property
  let π := P.linearAction.comp (D.archimedeanCentralizer C).subtype
  have hπ : IsAdmissibleGKModule π := P.admissible
  let : FiniteDimensional ℂ (S.toRepresentation.IntertwiningMap π) :=
    finiteDimensional_intertwiningMap_of_isAdmissible S.toRepresentation π
      (continuous_finiteTranslate D C S fun v => (hS v).1) hπ
  have h_int (v : S.toSubmodule) (x : P.Space) :
      Integrable (fun g : G₁ => (v : G → ℂ) g.val • P.action g.val x) μ :=
    Continuous.integrable_of_hasCompactSupport
      (((hS v).1.comp continuous_subtype_val).smul
        (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)))
      (hS v).2.1.smul_right
  let j (x : P.Space) : S.toRepresentation.IntertwiningMap π :=
    { toLinearMap :=
        { toFun := fun v => ∫ g : G₁, (v : G → ℂ) g.val • P.action g.val x ∂μ
          map_add' := fun a b => by
            simpa only [Submodule.coe_add, Pi.add_apply, add_smul] using
              integral_add (h_int a x) (h_int b x)
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
              ← smul_smul, integral_smul] }
      isIntertwining' := fun k => LinearMap.ext fun v =>
        integral_leftTranslate D C P μ k.val (v : G → ℂ) hχ
          (hS v).2.2 x (h_int v x) }
  let ev : S.toRepresentation.IntertwiningMap π →ₗ[ℂ] P.Space :=
    { toFun := fun T => T f₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V := LinearMap.range ev
  let : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range ev
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let T := P.integratedTestFunction μ f
  let T₀ : P.Space →L[ℂ] V := T.codRestrict V fun x => ⟨j x, rfl⟩
  have hT : (V.subtypeL.comp (ContinuousLinearMap.id ℂ V)).comp T₀ = T :=
    ContinuousLinearMap.ext fun _ => rfl
  have hTC : IsTraceClass ((V.subtypeL.comp (ContinuousLinearMap.id ℂ V)).comp T₀) :=
    isTraceClass_sandwich _ V.subtypeL T₀ (isTraceClass_of_finiteDimensional _)
  rw [hT] at hTC
  exact hTC

end Langlands.Shimura.KottwitzReal
