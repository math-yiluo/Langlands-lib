import Langlands.Algebra.ReducedNormRealExponential
import Langlands.Global.SimilitudeLocalSpecialUnitaryChart
import Langlands.Global.SimilitudeRealSliceLie

/-! # The real special unitary exponential chart -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Module NormedSpace Set _root_.Topology
open scoped TensorProduct Topology

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.LinearLieGroup
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]

local notation "A" => ℝ ⊗[ℚ] B

private local instance : Module ℚ ℝ := Algebra.toModule
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

section Coefficients

variable (F E : Type) (B)
  [Field F] [Field E] [Algebra ℚ F] [Algebra F E]
  [Algebra F B] [Algebra E B] [IsScalarTower ℚ F B]
  [IsScalarTower F E B] [FiniteDimensional ℚ F] [FiniteDimensional F E]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

local notation "S" => F ⊗[ℚ] ℝ
local notation "Z" => E ⊗[F] S
local notation "D" => Z ⊗[E] B

private local instance : Algebra ℝ S := Algebra.TensorProduct.rightAlgebra
private local instance : Algebra S Z := Algebra.TensorProduct.rightAlgebra
private local instance realCenterAlgebra : Algebra ℝ Z := Algebra.compHom Z (algebraMap ℝ S)
private local instance : IsScalarTower ℝ S Z := IsScalarTower.of_algebraMap_eq' rfl
private local instance realChartAlgebra : Algebra ℝ D := Algebra.compHom D (algebraMap ℝ Z)

private local instance realChartTower :
    @IsScalarTower ℝ Z D (realCenterAlgebra F E).toSMul
      (inferInstance : Algebra Z D).toSMul (realChartAlgebra B F E).toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl

private def realNormChart : A ≃ₐ[ℝ] D where
  toRingEquiv := (tensorEquiv ℚ F B ℝ).toRingEquiv.trans (tensorEquiv F E B S).toRingEquiv
  commutes' _ := rfl

set_option maxHeartbeats 600000 in
private theorem realNorm_expUnit :
    let n := (relativeNorm F E B S).comp (Units.map (tensorEquiv ℚ F B ℝ).toMonoidHom)
    let t := restrictedReducedTrace ℚ F E B ℝ
    (∀ x : A, t x = 0 → n (expUnit A x) = 1) ∧
      ∀ᶠ x in 𝓝 (0 : A), n (expUnit A x) = 1 ↔ t x = 0 := by
  intro n t
  let : Module.Finite ℝ S :=
    Module.Finite.equiv (Algebra.TensorProduct.commRight ℚ ℝ F).toLinearEquiv
  let : Module.Finite S Z :=
    Module.Finite.equiv (Algebra.TensorProduct.commRight F S E).toLinearEquiv
  let : Module.Finite ℝ Z := Module.Finite.trans S Z
  let : Algebra ℝ D := realChartAlgebra B F E
  let : Module ℝ D := @Algebra.toModule ℝ D _ _ (realChartAlgebra B F E)
  let : Module.Finite ℝ D := Module.Finite.equiv (realNormChart B F E).toLinearEquiv
  let : TopologicalSpace Z := moduleTopology ℝ Z
  let : IsModuleTopology ℝ Z := ⟨rfl⟩
  let : TopologicalSpace D := moduleTopology ℝ D
  let : IsModuleTopology ℝ D := ⟨rfl⟩
  let : NormedCommRing Z :=
    { BaseChange.finiteAlgebraNormedRing ℝ Z, (inferInstance : CommRing Z) with }
  let : NormedAlgebra ℝ Z := BaseChange.finiteAlgebraNormedAlgebra ℝ Z
  let : NormedRing D := BaseChange.finiteAlgebraNormedRing ℝ D
  let : NormedAlgebra ℝ D := BaseChange.finiteAlgebraNormedAlgebra ℝ D
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : CompleteSpace D := FiniteDimensional.complete ℝ D
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let : Algebra ℚ D := Algebra.compHom D (algebraMap ℚ ℝ)
  let e := realNormChart B F E
  have hn (x : A) : (n (expUnit A x) : Z) = exp (t x) := by
    change reducedNorm E B Z (e (exp x)) = exp (reducedTraceBaseChange E B Z (e x))
    rw [map_exp e e.toLinearMap.continuous_of_finiteDimensional]
    exact reducedNorm_exp_real E B Z (AlgEquiv.refl : D ≃ₐ[Z] D) (e x)
  have hforward (x : A) (hx : t x = 0) : n (expUnit A x) = 1 := by
    apply Units.ext
    rw [hn, hx, exp_zero, Units.val_one]
  refine ⟨hforward, ?_⟩
  let logChart := expPartialHomeomorph Z
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using t.continuous_of_finiteDimensional.tendsto 0
  filter_upwards [ht.eventually
    (logChart.open_source.mem_nhds (zero_mem_expPartialHomeomorph_source Z))] with x hx
  refine ⟨fun h => logChart.injOn hx (zero_mem_expPartialHomeomorph_source Z) ?_, hforward x⟩
  change exp (t x) = exp (0 : Z)
  rw [exp_zero, ← hn, h, Units.val_one]

end Coefficients

attribute [local instance] rationalFixedCenterAlgebra rationalFixedCenterRatTower
  rationalFixedCenterTower

variable [IsSimpleRing B] (σ : AlgebraInvolution ℚ B)

local notation "F" => σ.rationalFixedCenter
local notation "E" => RationalCenter B
local notation "S" => F ⊗[ℚ] ℝ
local notation "Z" => E ⊗[F] S

private local instance : Module ℚ F := Algebra.toModule

/-- The reduced norm on units of the real algebra, with coefficients in the
real scalar extension of the original center. -/
def realRestrictedReducedNorm : Aˣ →* Zˣ :=
  (relativeNorm F E B S).comp (Units.map (tensorEquiv ℚ F B ℝ).toMonoidHom)

/-- Real units satisfying the unitary equation and the reduced-norm-one equation.
The reduced norm uses the fixed field of `σ` for every involution `ρ`. -/
def realSpecialUnitaryUnits (ρ : AlgebraInvolution ℚ B) : Subgroup Aˣ :=
  (ρ.baseChange ℝ).unitary ⊓ σ.realRestrictedReducedNorm.ker

theorem mem_realSpecialUnitaryUnits_iff (ρ : AlgebraInvolution ℚ B) (u : Aˣ) :
    u ∈ σ.realSpecialUnitaryUnits ρ ↔
      (u : A) * ρ.baseChange ℝ u = 1 ∧ (σ.realRestrictedReducedNorm u : Z) = 1 := by
  rw [realSpecialUnitaryUnits, Subgroup.mem_inf, (ρ.baseChange ℝ).mem_unitary_iff,
    MonoidHom.mem_ker, ← Units.val_inj, Units.val_one]

private theorem mem_realSpecialUnitaryUnits_underlyingUnit
    (ρ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (f : (ρ.baseChange ℝ).similitudes →* σ.rationalNormMultiplierTarget hσ ℝ)
    (hf : ∀ g, ((f g).1.1 : Z) = σ.realRestrictedReducedNorm g.1.1)
    (hm : ∀ g, (f g).1.2 = (ρ.baseChange ℝ).multiplier g)
    (g : (ρ.baseChange ℝ).similitudes) :
    (ρ.baseChange ℝ).underlyingUnit g ∈ σ.realSpecialUnitaryUnits ρ ↔ g ∈ f.ker := by
  rw [σ.mem_realSpecialUnitaryUnits_iff, MonoidHom.mem_ker, Subtype.ext_iff]
  change ((g.1.1 : A) * ρ.baseChange ℝ g.1.1 = 1 ∧
      (σ.realRestrictedReducedNorm g.1.1 : Z) = 1) ↔ (f g).1 = (1, 1)
  have hscalar : algebraMap ℝ A (g.1.2 : ℝ) = 1 ↔ g.1.2 = 1 := by
    rw [← (algebraMap ℝ A).map_one, (algebraMap ℝ A).injective.eq_iff]
    exact Units.val_inj (a := g.1.2) (b := 1)
  have hnorm : (f g).1.1 = 1 ↔ (σ.realRestrictedReducedNorm g.1.1 : Z) = 1 := by
    rw [← Units.val_inj (a := (f g).1.1) (b := 1), Units.val_one, hf]
  rw [Prod.mk.injEq, hnorm, hm, and_comm,
    ((ρ.baseChange ℝ).mem_similitudes_iff g.1).mp g.2, hscalar]
  rfl

/-- The norm-multiplier kernel on real points has the defining equations of
the real special unitary subgroup. -/
theorem mem_realSpecialUnitaryUnits_underlyingUnit_iff (hσ : σ.IsSecondKind)
    (g : (σ.baseChange ℝ).similitudes) :
    (σ.baseChange ℝ).underlyingUnit g ∈ σ.realSpecialUnitaryUnits σ ↔
      g ∈ (σ.rationalNormMultiplierMap hσ ℝ).ker :=
  σ.mem_realSpecialUnitaryUnits_underlyingUnit σ hσ (σ.rationalNormMultiplierMap hσ ℝ)
    (fun _ => rfl) (fun _ => rfl) g

/-- For a hermitian twist, the same equations use the original fixed field. -/
theorem mem_realSpecialUnitaryUnits_twist_underlyingUnit_iff (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) (g : ((σ.hermitianTwist a ha).baseChange ℝ).similitudes) :
    ((σ.hermitianTwist a ha).baseChange ℝ).underlyingUnit g ∈
        σ.realSpecialUnitaryUnits (σ.hermitianTwist a ha) ↔
      g ∈ (σ.rationalTwistNormMultiplierMap hσ ℝ a ha).ker :=
  σ.mem_realSpecialUnitaryUnits_underlyingUnit (σ.hermitianTwist a ha) hσ
    (σ.rationalTwistNormMultiplierMap hσ ℝ a ha) (fun _ => rfl) (fun _ => rfl) g

set_option maxHeartbeats 600000 in
/-- Exponentiation maps the extended skew reduced-trace-zero submodule into the
real special unitary subgroup and gives its Lie chart near the identity. -/
theorem isExpLieAlgebra_realSpecialUnitaryUnits (ρ : AlgebraInvolution ℚ B) :
    IsExpLieAlgebra (σ.realSpecialUnitaryUnits ρ) (ρ.rationalSpecialUnitaryLie.baseChange ℝ) := by
  let τ := ρ.baseChange ℝ
  let e := expPartialHomeomorph A
  obtain ⟨hnorm, hnormNear⟩ := realNorm_expUnit B F E
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hskew, htrace⟩ := (σ.mem_baseChange_rationalSpecialUnitaryLie_iff ℝ ρ x).mp hx
    have hτx : τ x = -x := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hskew)
    refine (σ.mem_realSpecialUnitaryUnits_iff ρ _).mpr ⟨?_, ?_⟩
    · change exp x * τ (exp x) = 1
      rw [Langlands.RealReductive.involution_apply_exp, hτx]
      exact (expUnit A x).val_inv
    · have hnu : σ.realRestrictedReducedNorm (expUnit A x) = 1 := hnorm x htrace
      rw [hnu, Units.val_one]
  · obtain ⟨U, hU, hUopen, h0U⟩ := mem_nhds_iff.mp hnormNear
    refine ⟨e.source ∩ τ ⁻¹' e.source ∩ Neg.neg ⁻¹' e.source ∩ U,
      ?_, ?_, fun _ hx => hx.1.1.1, ?_⟩
    · have hτ : Continuous τ := τ.linear.continuous_of_finiteDimensional
      exact ((e.open_source.inter (e.open_source.preimage hτ)).inter
        (e.open_source.preimage continuous_neg)).inter hUopen
    · have h₀ : (0 : A) ∈ e.source := zero_mem_expPartialHomeomorph_source A
      exact ⟨⟨⟨h₀, by simpa [τ] using h₀⟩, by simpa using h₀⟩, h0U⟩
    · rintro x ⟨⟨⟨_, hxτ⟩, hxneg⟩, hxU⟩ hx
      obtain ⟨hu, hn⟩ := (σ.mem_realSpecialUnitaryUnits_iff ρ _).mp hx
      change exp x * τ (exp x) = 1 at hu
      have he : exp (τ x) = exp (-x) := by
        rw [← Langlands.RealReductive.involution_apply_exp]
        calc
          τ (exp x) = (exp (-x) * exp x) * τ (exp x) := by
            rw [show exp (-x) * exp x = 1 from (expUnit A x).inv_val, one_mul]
          _ = exp (-x) := by rw [mul_assoc, hu, mul_one]
      have hτx := e.injOn hxτ hxneg he
      refine (σ.mem_baseChange_rationalSpecialUnitaryLie_iff ℝ ρ x).mpr ⟨?_, ?_⟩
      · change x + τ x = 0
        rw [hτx, add_neg_cancel]
      · have hnu : σ.realRestrictedReducedNorm (expUnit A x) = 1 :=
          (Units.val_inj (a := σ.realRestrictedReducedNorm (expUnit A x)) (b := 1)).mp hn
        exact (hU hxU).mp hnu

end Langlands.Shimura.AlgebraInvolution
