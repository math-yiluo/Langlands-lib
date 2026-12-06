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

omit [IsScalarTower E F A] in
private theorem scalarPoint_normalized_mul (a : G) (t : G₁) :
    ((normalized σ a * t : G₁) : G) =
      scalarPoint σ ((scale σ a)⁻¹) * (a * t.val) := by
  change ((scalarPoint σ (scale σ a))⁻¹ * a) * t.val = _
  rw [map_inv, mul_assoc]

omit [IsScalarTower E F A] in
private theorem inv_mul_eq_scalarPoint_normalized (a : G) (t : G₁) :
    a⁻¹ * t.val = scalarPoint σ ((scale σ a)⁻¹) * (((normalized σ a)⁻¹ * t : G₁) : G) := by
  have ha := scalarPoint_mul_normalized σ a
  let z := scalarCentral σ ((scale σ a)⁻¹)
  have hz : Commute ((normalized σ a).val)⁻¹ (z : G) :=
    Subgroup.mem_center_iff.mp z.property _
  calc
    a⁻¹ * t.val = ((scalarPoint σ (scale σ a) * (normalized σ a).val)⁻¹) * t.val := by rw [ha]
    _ = ((normalized σ a).val)⁻¹ * (z : G) * t.val := by
      rw [mul_inv_rev, ← (_root_.map_inv (scalarPoint σ) (scale σ a))]
      rfl
    _ = _ := by
      rw [hz.eq, mul_assoc]
      rfl

omit [IsScalarTower E F A] in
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

private theorem properties_of_mem_leftOrbitSpan :
    ∀ v ∈ orbitSpan Λ f.toFun, Continuous v ∧
      HasCompactSupport (fun g : G₁ => v g.val) ∧
      ∀ (r : positiveRealScalars) (y : G),
        v (scalarPoint σ r.val * y) = (χ (scalarCentral σ r.val) : ℂ) * v y := by
  let : Module.Finite ℚ A := D.finite_rat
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

private theorem exists_common_range_of_translateMaps
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (S : Subrepresentation Λ) [FiniteDimensional ℂ S.toSubmodule]
    (hS : ∀ v : S.toSubmodule, Continuous (v : G → ℂ)) (s : S.toSubmodule) :
    ∃ M : Submodule ℂ P.Space, FiniteDimensional ℂ M ∧ M ≤ P.finitePart.toSubmodule ∧
      ∀ (f : TestFunction σ χ) (T : S.toRepresentation.IntertwiningMap Λ),
        T s = f.toFun → (∀ v, T v ∈ orbitSpan Λ f.toFun) →
        ∀ x, P.integratedTestFunction μ f x ∈ M := by
  let : Module.Finite ℚ A := D.finite_rat
  let π := P.linearAction.comp (D.archimedeanCentralizer C).subtype
  have hπ : IsAdmissibleGKModule π := P.admissible
  let : FiniteDimensional ℂ (S.toRepresentation.IntertwiningMap π) :=
    finiteDimensional_intertwiningMap_of_isAdmissible S.toRepresentation π
      (continuous_finiteTranslate D C S hS) hπ
  let ev : S.toRepresentation.IntertwiningMap π →ₗ[ℂ] P.Space :=
    { toFun := fun J => J s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.range ev, LinearMap.finiteDimensional_range ev, ?_, ?_⟩
  · rintro _ ⟨J, rfl⟩
    change IsFiniteVector π (J s)
    have hs : IsFiniteVector S.toRepresentation s := by
      unfold IsFiniteVector
      infer_instance
    exact hs.map J
  intro f T hTs hT x
  have hTprop (v : S.toSubmodule) := properties_of_mem_leftOrbitSpan D C f (T v) (hT v)
  have h_int (v : S.toSubmodule) :
      Integrable (fun g : G₁ => T v g.val • P.action g.val x) μ :=
    Continuous.integrable_of_hasCompactSupport
      (((hTprop v).1.comp continuous_subtype_val).smul
        (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)))
      (hTprop v).2.1.smul_right
  let J : S.toRepresentation.IntertwiningMap π :=
    { toLinearMap :=
        { toFun := fun v => ∫ g : G₁, T v g.val • P.action g.val x ∂μ
          map_add' := fun a b => by
            simpa only [map_add, Pi.add_apply, add_smul] using
              integral_add (h_int a) (h_int b)
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul,
              ← smul_smul, integral_smul] }
      isIntertwining' := fun k => LinearMap.ext fun v => by
        change (∫ g : G₁, T (S.toRepresentation k v) g.val • P.action g.val x ∂μ) = _
        rw [Representation.IntertwiningMap.isIntertwining _ _ T k v]
        exact integral_leftTranslate D C P μ k.val (T v) hχ (hTprop v).2.2 x (h_int v) }
  refine ⟨J, ?_⟩
  change (∫ g : G₁, T s g.val • P.action g.val x ∂μ) = P.integratedTestFunction μ f x
  rw [hTs, P.integratedTestFunction_apply]

/-- In an admissible representation with the inverse central character, a
Harris test with finite-dimensional span under left translation by `K_∞`
acts by a finite-rank, hence trace-class, operator. -/
theorem isTraceClass_integratedTestFunction_of_isFiniteVector
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (hf : IsFiniteVector Λ f.toFun) :
    IsTraceClass (P.integratedTestFunction μ f) := by
  let S := orbitSubrepresentation Λ f.toFun
  let : FiniteDimensional ℂ S.toSubmodule := hf
  let f₀ : S.toSubmodule := ⟨f.toFun, self_mem_orbitSpan _ _⟩
  have hS (v : S.toSubmodule) : Continuous (v : G → ℂ) :=
    (properties_of_mem_leftOrbitSpan D C f _ v.property).1
  obtain ⟨M, hM, _, hle⟩ := exists_common_range_of_translateMaps D C P μ hχ S hS f₀
  let ι : S.toRepresentation.IntertwiningMap Λ :=
    ⟨S.toSubmodule.subtype, fun k => LinearMap.ext fun v => rfl⟩
  let : FiniteDimensional ℂ M := hM
  let : CompleteSpace M := FiniteDimensional.complete ℂ M
  let T := P.integratedTestFunction μ f
  let T₀ := T.codRestrict M (hle f ι rfl fun v => v.property)
  have hT : M.subtypeL.comp T₀ = T :=
    ContinuousLinearMap.ext fun _ => rfl
  change IsTraceClass T
  rw [← hT]
  exact (operatorTrace_finite_compression M.subtypeL T₀).1

/-- Multiplication of a left-finite function by left-invariant cutoffs preserves
a common finite-dimensional image for the resulting test operators. -/
def HarrisLeftInvariantCutoffImageStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C),
    HasCentralCharacter σ P.linearAction χ⁻¹ →
  ∀ b : G → ℂ, Continuous b → IsFiniteVector Λ b →
    ∃ M : Submodule ℂ P.Space, FiniteDimensional ℂ M ∧ M ≤ P.finitePart.toSubmodule ∧
      ∀ (f : TestFunction σ χ) (η : G → ℂ),
        (∀ (k : K) (g : G), η (k.val⁻¹ * g) = η g) →
        (∀ g, f.toFun g = η g * b g) →
        ∀ x, P.integratedTestFunction μ f x ∈ M

theorem harrisLeftInvariantCutoffImage :
    HarrisLeftInvariantCutoffImageStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hχ b hb hbfin
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let S := orbitSubrepresentation Λ b
  let : FiniteDimensional ℂ S.toSubmodule := hbfin
  let b₀ : S.toSubmodule := ⟨b, self_mem_orbitSpan _ _⟩
  have hS' : ∀ v ∈ orbitSpan Λ b, Continuous v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact hb.comp (continuous_const.mul continuous_id)
    | zero => exact continuous_zero
    | add v w _ _ hv hw => exact hv.add hw
    | smul c v _ hv => exact continuous_const.smul hv
  obtain ⟨M, hM, hle, htest⟩ :=
    exists_common_range_of_translateMaps D C P μ hχ S (fun v => hS' _ v.property) b₀
  refine ⟨M, hM, hle, fun f η hη hf => ?_⟩
  let U : Representation.IntertwiningMap Λ Λ :=
    { toLinearMap :=
        { toFun := fun v g => η g * v g
          map_add' := fun v w => funext fun g => mul_add _ _ _
          map_smul' := fun c v => funext fun g => mul_left_comm _ _ _ }
      isIntertwining' := fun k => LinearMap.ext fun v => funext fun g => by
        change η g * v (k.val⁻¹ * g) = η (k.val⁻¹ * g) * v (k.val⁻¹ * g)
        rw [hη] }
  let ι : S.toRepresentation.IntertwiningMap Λ :=
    ⟨S.toSubmodule.subtype, fun k => LinearMap.ext fun v => rfl⟩
  have he : U b = f.toFun := funext fun g => (hf g).symm
  apply htest f (U.comp ι) he
  intro v
  change U (v : G → ℂ) ∈ orbitSpan Λ f.toFun
  rw [← he, ← map_orbitSpan U]
  exact Submodule.mem_map_of_mem v.property

end Langlands.Shimura.KottwitzReal
