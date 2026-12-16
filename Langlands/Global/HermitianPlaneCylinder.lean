import Langlands.Global.HermitianPlaneInclusion
import Langlands.Global.HermitianRealBallCharts

/-! # Coefficient independence of plane cylinders -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel
open Metric
section Local
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : AlgebraInvolution ℝ A) (a t : A) (ha : τ a = a) (ht : τ t = t)
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (w : S →L[ℝ] A) (hw : ∀ z, τ (w z) = -w z)

/-- Plane parameters have zero mixing terms with the fixed line. -/
theorem framePlaneParameters_val (v : S × A × S) :
    (framePlaneParameters τ a ha w hw v).val = (framePlaneParameters τ t ht w hw v).val := by
  apply LinearEquiv.ext
  rintro ⟨x,y,z⟩
  change (frameBallPivot τ a ha 0 v.2.1 (w v.1) (hw v.1)).val
      ((frameBallRadical τ a ha 0 (w v.2.2) (hw v.2.2)).val (x,y,z)) =
    (frameBallPivot τ t ht 0 v.2.1 (w v.1) (hw v.1)).val
      ((frameBallRadical τ t ht 0 (w v.2.2) (hw v.2.2)).val (x,y,z))
  simp [frameBallRadical_apply,frameBallPivot_apply]

end Local
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
local notation "S" => σ.baseChange ℝ
local notation "U" => extendedFrameUnitary σ a Af
local notation "T" => adelicUnitaryAction σ a
local notation "p" => frameBallProjection S (realLevel σ a)

/-- The finite projection at a fixed frame vector. -/
def frameFiniteProjection (x : Xf) (g : U) : Xf := (g⁻¹).val x

variable [IsSimpleRing B]

theorem frameOrbitProjection_zero_prod (ha : IsUnit (a:B)) :
    frameOrbitProjection σ a T 0 =
      Prod.map (p (0,1,0)) (frameFiniteProjection σ a (0,1,0)) := by
  funext g
  unfold frameOrbitProjection
  rw [frameRepresentative_zero σ a ha,show frameDiagonal (B := B) (0,1,0) =
    ((0,1,0),(0,1,0)) by simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩]
  rfl

theorem frameOrbitProjection_coeff_prod :
    frameOrbitProjection σ a T a =
      Prod.map (p (1,0,0)) (frameFiniteProjection σ a (1,0,0)) := by
  funext g
  unfold frameOrbitProjection
  rw [frameRepresentative_coeff,show frameDiagonal (B := B) (1,0,0) =
    ((1,0,0),(1,0,0)) by simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩]
  rfl

variable (t : rationalLevels σ) (ht : IsUnit (t:B))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] σ.realSkew)
local notation "K" => adelicFrameStabilizer σ t t
local notation "j" => framePlaneInclusion σ a t ht
local notation "w" => frameBallSkew σ e
local notation "hw" => frameBallSkew_mem σ e
local notation "ka" => framePlaneParameters S (realLevel σ a) (realLevel_symmetric σ a) w hw
local notation "kt" => framePlaneParameters S (realLevel σ t) (realLevel_symmetric σ t) w hw

/-- Mass on the common plane with real parameters in a ball and restriction `D`. -/
def framePlaneBallMass (κ : Measure K) (D : Set K) (r : ℝ) : ℝ≥0∞ :=
  κ (((fun g : K => g.val.1) ⁻¹' ((fun z => (kt z)⁻¹) '' ball 0 r)) ∩ D)

/-- The coefficient of the ambient form enters only through the pullback
of the finite subgroup to the common plane. -/
theorem framePlaneBallMass_eq (κ : Measure K) (C : Subgroup U) (r : ℝ) :
    κ (((fun g : K => (j g).1) ⁻¹' ((fun z => (ka z)⁻¹) '' ball 0 r)) ∩
        ((fun g : K => (j g).2) ⁻¹' (C : Set U))) =
      framePlaneBallMass σ t e κ ((fun g : K => (j g).2) ⁻¹' (C : Set U)) r := by
  unfold framePlaneBallMass
  congr 2
  ext g
  simp only [mem_preimage,mem_image,inv_eq_iff_eq_inv,Subtype.ext_iff]
  simp only [framePlaneParameters_val S _ (realLevel σ t) (realLevel_symmetric σ a)
    (realLevel_symmetric σ t) w hw]
  rfl

end Langlands.Global.WeilSiegel
