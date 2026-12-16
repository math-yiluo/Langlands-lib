import Langlands.Global.HermitianPlaneCylinder
import Langlands.Global.HermitianUniformScales
import Langlands.Global.HermitianNullCylinder
import Langlands.Global.HermitianNullBallVolume
import Langlands.Global.OrbitStabilizerTransfer

/-! # Plane density and the relative frame scale -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
open LeftCosetSpace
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

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "L" => adelicFrameLineGroup σ a
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ
local notation "N" => adelicFrameNullGroup σ a
local notation "H" => adelicFrameUnitary σ a
local notation "T" => adelicUnitaryAction σ a
local notation "k" => frameNullInclusion σ a
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup secondCountable_adelicFrameNullGroup
  borel_adelicFrameNullGroup secondCountable_adelicFrameSkew borel_adelicFrameSkew

variable (ha : IsUnit (a:B))
local notation "U" => extendedFrameUnitary σ a ℝ
local notation "Uf" => extendedFrameUnitary σ a Af
local notation "N₂" => frameNullGroup W a₂
local notation "q₀" => frameFiniteProjection σ a (0,1,0)
local notation "q₁" => frameFiniteProjection σ a (1,0,0)
local notation "F" => finiteFrameNullChart σ a ha

variable (ρ' : Measure (frameLineGroup (σ.baseChange Af) (finiteLevel σ a)))
    (dp' : Measure (Af ⊗[ℚ] B)) (ds' : Measure (frameSkew (σ.baseChange Af)))
local notation "η₂" => triangularGroupMeasure F ρ' dp' ds'

/-- Finite null stabilizer mass times the ratio of the projected finite
masses, divided by the real regular determinant of the coefficient. -/
def frameFiniteRatio (ν : rationalLevels σ → Measure Xf) (C : Subgroup Uf) : ℝ :=
  (η₂ ((N₂).subtype ⁻¹' (C : Set Uf))).toReal * (ν 0 (q₀ '' C)).toReal /
    (|LinearMap.det (LinearMap.mulLeft ℝ (realLevel σ a))| * (ν a (q₁ '' C)).toReal)

variable (ρ : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (dp : Measure (ℝ ⊗[ℚ] B)) (ds : Measure (frameSkew (σ.baseChange ℝ)))
    [SigmaFinite ρ] [SigmaFinite dp] [SigmaFinite ds]
    [SigmaFinite ρ'] [SigmaFinite dp'] [SigmaFinite ds']
    [(ρ.prod ρ').IsHaarMeasure] [(dp.prod dp').IsAddHaarMeasure] [(ds.prod ds').IsAddHaarMeasure]

variable [IsSimpleRing B]
variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
variable (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
variable (t : rationalLevels σ) (ht : IsUnit (t:B))
local notation "K" => adelicFrameStabilizer σ t t
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range (frameUnitaryDiagonal σ t))
local notation "j" => framePlaneInclusion σ a t ht
local notation "h₁" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "hb" => realLevel_symmetric σ a
local notation "R" => frameNullChart S a₁ h₁ hb (2:ℝ)⁻¹ (by norm_num)
local notation "η₁" => triangularGroupMeasure R ρ dp ds
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] σ.realSkew)
local notation "w" => frameBallSkew σ e
local notation "hw" => frameBallSkew_mem σ e
local notation "n" => finrank ℝ (E × A × E)
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology

include h ha hσ hdiv
/-- The ratio of the null and plane scales is detected by the common plane
cylinder density. The line measure enters through its real chart and the
finite null stabilizer mass. -/
theorem IsNormalizedFrameFamily.plane_density (κ : Measure K) [κ.IsHaarMeasure]
    {v : ℝ≥0∞} (hv : HasFiniteDomainMass Γ κ v)
    {u : E → frameLineGroup S a₁}
    (hu : IsFrameLineVariation S a₁ u (frameBallLine σ a e h₁))
    (hn : Filter.map u (nhds 0) = nhds 1) {α : ℝ}
    (hvol : HasBallImageVolume (frameNullBall S a₁ hb w hw u) η₁ n α)
    (C : Subgroup Uf) (hC : IsCompact (C : Set Uf)) (hν : (ν a (q₁ '' C)).toReal ≠ 0) :
    ∃ r, HasFrameLineScale σ a t ha ht (ρ.prod ρ') (dp.prod dp') (ds.prod ds') κ r ∧
      HasRelativeOrbitDensity (framePlaneBallMass σ t e κ ((fun g : K => (j g).2) ⁻¹' (C : Set Uf)))
        n (α * frameFiniteRatio σ a ha ρ' dp' ds' ν C) r := by
  let μ : Measure U := Measure.haar
  let μ' : Measure Uf := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : μ'.IsHaarMeasure := by unfold μ'; infer_instance
  have hμ : (μ.prod μ').IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have hr := frameLine_rightInvariant σ a ha hdiv (ρ.prod ρ')
  obtain ⟨s,hs⟩ := h.null_uniformScale σ a ha (ρ.prod ρ') (dp.prod dp') (ds.prod ds')
    c b hσ hdiv (μ.prod μ')
  obtain ⟨s',hs'⟩ := h.plane_uniformScale σ a ha c b hσ hdiv (μ.prod μ') t ht κ hv
  refine ⟨s/s',⟨_,_,c,b,dx,dw,dy,ν,μ.prod μ',s',inferInstance,inferInstance,inferInstance,hμ,h,?_,
    hs'.witness⟩,?_⟩
  · rw [ENNReal.mul_div_cancel hs'.witness.1 hs'.witness.2.1]
    exact hs.witness
  rw [frameOrbitProjection_zero_prod σ a ha] at hs
  rw [frameOrbitProjection_coeff_prod] at hs'
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts σ a c b
  obtain ⟨dv,_,_,_,hdv,_,_,hm,_⟩ := h
  let j₀ : N →* U := (MonoidHom.fst _ _).comp k
  let j₁ : K →* U := (MonoidHom.fst _ _).comp j
  obtain ⟨hf,hg,he,Q,hfQ,hgQ⟩ := realFrameBallCharts σ a e h₁ c j₀ j₁
    (fun g => g.1.property) (fun g => ((mem_frameStabilizer_coeff σ t _).mp g.property).1)
    hu hn hm.1
  have hq (x : Xf) : MeasurableSet (frameFiniteProjection σ a x '' C) :=
    (hC.image (continuous_frameUnitary_eval_inv W a₂ x)).measurableSet
  have hd : |LinearMap.det (LinearMap.mulLeft ℝ (realLevel σ a))| ≠ 0 :=
    abs_ne_zero.mpr (det_frameMultiplier_ne_zero (h₁).unit)
  let : OpensMeasurableSpace U := inferInstance
  let : μ.IsOpenPosMeasure := inferInstance
  let : IsLocallyFiniteMeasure μ := inferInstance
  exact hf.transfer_stabilizer hg he hfQ hgQ (l := (MonoidHom.snd _ _).comp k)
    (l' := (MonoidHom.snd _ _).comp j) (q := q₀) (q' := q₁) (μ := μ) (μ' := μ')
    (ν := ν 0) (ω := ν a) hs hs' C hC.measurableSet (hC.measure_lt_top.ne) (hq _) (hq _)
    (frameBallFactor_pos σ c e (dx := dx) (dv := dv)).ne' hd hν hvol
    (fun r => adelicFrameNullMeasure_cylinder σ a ha ρ dp ds ρ' dp' ds'
      (frameNullBall S a₁ hb w hw u) (Metric.ball 0 r) C)
    (framePlaneBallMass_eq σ a t ht e κ C)

end Langlands.Global.WeilSiegel
