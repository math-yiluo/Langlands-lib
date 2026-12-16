import Langlands.Global.HermitianNullBall
import Langlands.Global.HermitianNullChart
import Langlands.Global.HermitianLineBall

/-! # Volume of real null stabilizer balls -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module Set Metric MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel

/-- Transport a ball mass formula back through a measurable isomorphism. -/
theorem HasBallImageVolume.of_measurableEquiv {E X Y : Type*} [NormedAddCommGroup E]
    [MeasurableSpace X] [MeasurableSpace Y] {f : E → X} {μ : Measure Y} {n : ℕ} {c : ℝ}
    (e : X ≃ᵐ Y) (h : HasBallImageVolume (e ∘ f) μ n c) :
    HasBallImageVolume f (μ.map e.symm) n c := by
  have he (r : ℝ) : μ.map e.symm (f '' ball 0 r) = μ ((e ∘ f) '' ball 0 r) := by
    rw [e.symm.map_apply, ← e.image_eq_preimage_symm, image_image]
    rfl
  simpa only [HasBallImageVolume,measureReal_def,he] using h

section Real
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    [IsModuleTopology ℝ A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (τ : AlgebraInvolution ℝ A) (a : A) (ha : τ a = a) (h : IsUnit a)
local notation "L" => frameLineGroup τ a
local notation "N" => frameNullGroup τ a
local notation "J" => frameSkew τ
local notation "C" => frameNullChart τ a h ha (2:ℝ)⁻¹ (by norm_num)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (e : S ≃ₗ[ℝ] frameSkew τ)

/-- Contribution of the two additive coordinates to the leading volume. -/
def frameNullAddFactor (dp : Measure A) (ds : Measure J) : ℝ :=
  dp.real (ball 0 1) * ds.real (e '' ball 0 1)

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
theorem frameNullAddFactor_pos (dp : Measure A) (ds : Measure J)
    [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] : 0 < frameNullAddFactor τ e dp ds := by
  let D := e.toContinuousLinearEquiv
  let : MeasurableSpace S := borel _
  let : BorelSpace S := ⟨rfl⟩
  let η := ds.map D.symm
  let : η.IsAddHaarMeasure := D.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map ds
    D.symm.continuous D.continuous
  have he : η (ball 0 1) = ds (D '' ball 0 1) := by
    rw [show η = _ from rfl,Measure.map_apply D.symm.continuous.measurable measurableSet_ball,
      D.image_eq_preimage_symm]
  apply mul_pos (ENNReal.toReal_pos (measure_ball_pos dp 0 one_pos).ne' measure_ball_ne_top)
  change 0 < (ds (D '' ball 0 1)).toReal
  rw [← he]
  exact ENNReal.toReal_pos (measure_ball_pos η 0 one_pos).ne' measure_ball_ne_top

variable (w : S →L[ℝ] A) (hw : ∀ z, τ (w z) = - w z)
local notation "K" => (S × A × S)

set_option maxHeartbeats 800000 in
/-- The leading coefficient for the null stabilizer is the product of the
line coefficient and the shift and skew ball masses. -/
theorem frameNullBall_volume {u : S → frameLineGroup τ a}
    (he : ∀ z, w z = (e z : A)) {μ : Measure L} (dp : Measure A) (ds : Measure J)
    [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] {c : ℝ}
    (hu : HasBallImageVolume u μ (finrank ℝ S) c) :
    HasBallImageVolume (frameNullBall τ a ha w hw u) (triangularGroupMeasure C μ dp ds)
      (finrank ℝ K) (c * frameNullAddFactor τ e dp ds) := by
  have hcoord : C ∘ frameNullBall τ a ha w hw u = Prod.map u (Prod.map id e) := by
    funext z
    change frameNullHomeomorph τ a h ha (2:ℝ)⁻¹ (by norm_num)
      (frameNullBall τ a ha w hw u z) = _
    rw [frameNullBall_coordinates]
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (he _)))
  have hv : HasBallImageVolume e ds (finrank ℝ S) (ds.real (e '' ball 0 1)) :=
    hasBallImageVolume_of_equiv ds (D := e.toContinuousLinearEquiv)
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasStrictFDerivAt
  apply HasBallImageVolume.of_measurableEquiv C
  rw [hcoord,finrank_prod,finrank_prod]
  exact hu.prod ((hasBallImageVolume_id dp).prod hv)

end Real

section Line
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    {σ ρ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable (ht : IsFrameLineTwist σ a ρ) (h : IsUnit (realLevel σ a))
    {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
local notation "τ" => σ.baseChange ℝ
local notation "b" => realLevel σ a
local notation "hb" => realLevel_symmetric σ a
local notation "L" => frameLineGroup τ b
local notation "e" => β.equivFun.symm
local notation "C" => frameNullChart τ b h hb (2:ℝ)⁻¹ (by norm_num)
local notation "w" => frameBallSkew σ e
local notation "hw" => frameBallSkew_mem σ e
local notation "u" => ht.lineExp h e
local notation "S" => (Fin n → ℝ)

set_option maxHeartbeats 950000 in
/-- Normalize the line for a prescribed skew basis. The remaining two
additive measures can then be varied independently. -/
theorem IsFrameLineTwist.exists_nullBallVolume :
    ∃ μ : Measure L, μ.IsHaarMeasure ∧
      (ht.lie h).HasExponentialDensity μ ρ.realSkewTraceForm
        (Real.sqrt |(ρ.realSkewTraceForm.toMatrix (ht.lineBasis h β)).det|)⁻¹ ∧
      ∀ (dp : Measure A) (ds : Measure σ.realSkew), dp.IsAddHaarMeasure → ds.IsAddHaarMeasure →
        HasBallImageVolume (frameNullBall τ b hb w hw u) (triangularGroupMeasure C μ dp ds)
          (finrank ℝ (S × A × S)) (2 ^ n * frameNullAddFactor τ e dp ds) := by
  obtain ⟨μ,hμ,hD,hv⟩ := ht.exists_lineHaar h β
  refine ⟨μ,hμ,hD,fun dp ds hp hs => ?_⟩
  have he : finrank ℝ S = n := by simp
  exact frameNullBall_volume τ b hb h e w hw (fun _ => rfl) dp ds (by rwa [he])

end Line
end Langlands.Global.WeilSiegel
