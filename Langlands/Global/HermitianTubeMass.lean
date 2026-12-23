import Langlands.Global.HermitianRealPlaneTube
import Langlands.Global.HermitianPlaneScale
import Langlands.Global.HermitianPlaneNormalization

/-! # From a finite plane rectangle to a comparison of quotient masses -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory Topology Set NumberField
open scoped TensorProduct ENNReal
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

section General
variable {H P : Type*} [TopologicalSpace H] [TopologicalSpace P] [MeasurableSpace H] [MeasurableSpace P]

/-- A mass obtained from an ambient quotient mass `v` by a factor whose
reciprocal occurs in a tube coefficient with finite contribution `w`. -/
def HasTubeMass (μ : Measure H) (ν : Measure P) (n : ℕ) (p₀ : P) (sectionMap : P → H)
    (q : H → ℝ) (v w x : ℝ≥0∞) : Prop :=
  ∃ (s : ℝ≥0∞) (g : (Fin n → ℝ) × P → H), s ≠ 0 ∧ s ≠ ∞ ∧ x = v * s ∧
    IsTubeChart sectionMap p₀ q g ∧ HasTubeVolume g μ ν n (2 ^ n * (w * s⁻¹).toReal)

variable [LocallyCompactSpace P] [T2Space P] {μ : Measure H} {ν : Measure P}
    [ν.Regular] [ν.IsOpenPosMeasure] {n : ℕ} {p₀ : P} {sectionMap : P → H}
    {q : H → ℝ} {v w x y : ℝ≥0∞}

theorem HasTubeMass.unique (h : HasTubeMass μ ν n p₀ sectionMap q v w x)
    (h' : HasTubeMass μ ν n p₀ sectionMap q v w y) (hw : w ≠ 0) (hw' : w ≠ ∞) : x = y := by
  obtain ⟨s,g,hs,hs',rfl,hg,h₁⟩ := h
  obtain ⟨t,f,ht,ht',rfl,hf,h₂⟩ := h'
  have hp (s : ℝ≥0∞) (h : s ≠ 0) (h' : s ≠ ∞) : 0 < (2:ℝ) ^ n * (w * s⁻¹).toReal :=
    mul_pos (by positivity) (ENNReal.toReal_pos (mul_ne_zero hw (ENNReal.inv_ne_zero.mpr h'))
      (ENNReal.mul_ne_top hw' (ENNReal.inv_ne_top.mpr h)))
  have he := h₁.eq h₂ hg hf (hp s hs hs') (hp t ht ht')
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv] at he
  have he' := mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)) he
  have hst := inv_injective (mul_left_cancel₀ (ENNReal.toReal_pos hw hw').ne' he')
  rw [← ENNReal.ofReal_toReal hs',hst,ENNReal.ofReal_toReal ht']
end General

local notation "Af" => FiniteAdeles ℚ
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
variable {R : Type} [Ring R] [Algebra ℚ R] [Module.Finite ℚ R]
local notation "A" => ℝ ⊗[ℚ] R
local notation "F" => Af ⊗[ℚ] R
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := R) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := R) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := R) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Fˣ := borel _
private local instance : BorelSpace Fˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology Fˣ := by
  let : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Fˣ := by
  let : LocallyCompactSpace Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup planeStabilizer_secondCountable planeStabilizer_locallyCompact
  planeIsometriesOver_locallyCompact
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    {θ : AlgebraInvolution ℚ D} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
    {e f : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D} {k : Option ι → Dˣ}
    (ht : IsFrameAdjoint σ (a:B) τ) (h : IsDiagonalChart τ θ f d) (b : D)
    (hb : b + θ b = d none)
local notation "c" => (d ∘ some)
local notation "Ar" => ℝ ⊗[ℚ] D
local notation "Xf" => planeSpaceOver ι D Af
local notation "G" => planeIsometriesOver θ c ℝ
local notation "Gf" => planeIsometriesOver θ c Af
local notation "K" => extendedPlaneStabilizer θ c b ℝ
local notation "Kf" => extendedPlaneStabilizer θ c b Af
local notation "L" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)
local notation "Lf" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "Φ" => ht.planeFactorEquiv h b hb ℝ
local notation "Ψ" => ht.planeFactorEquiv h b hb Af
local notation "T" => ht.linePlaneEquiv a h b hb
local notation "πf" => planeFactorProjection θ c b Af

/-- The product of the finite stabilizer and orbit masses over an ambient rectangle. -/
def IsFrameAdjoint.HasFinitePlaneMass (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ f d) (b : D) (hb : b + θ b = d none)
    (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))))
    (ν : Measure (planeSpaceOver ι D Af)) (C : Set (planeIsometriesOver θ (d ∘ some) Af))
    (w : ℝ≥0∞) : Prop :=
  ∃ (D₀ : Set (extendedPlaneStabilizer θ (d ∘ some) b Af)) (O : Set (planeSpaceOver ι D Af)),
    IsOrbitRectangle (extendedPlaneStabilizer θ (d ∘ some) b Af).subtype
      (planeFactorProjection θ (d ∘ some) b Af) C D₀ O ∧ MeasurableSet C ∧ MeasurableSet O ∧
    ρ (ht.planeFactorEquiv h b hb Af ⁻¹' D₀) ≠ ∞ ∧ ν O ≠ ∞ ∧
    ρ (ht.planeFactorEquiv h b hb Af ⁻¹' D₀) * ν O = w

variable (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (ρ : Measure (frameLineGroup (σ.baseChange (FiniteAdeles ℚ)) ((1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (a:B))))
    [η.IsHaarMeasure] [ρ.IsHaarMeasure]
private local instance : LocallyCompactSpace L :=
  (isClosed_frameLineGroup (σ.baseChange ℝ) (realLevel σ a)).locallyCompactSpace
private local instance : LocallyCompactSpace Lf :=
  (isClosed_frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))).locallyCompactSpace
private local instance : SecondCountableTopology Lf := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : T2Space G := pairingIsometryT2 ℝ _
private local instance : T2Space Gf := pairingIsometryT2 Af _
private local instance : IsTopologicalGroup G := pairingIsometryTopologicalGroup ℝ _
private local instance : IsTopologicalGroup Gf := pairingIsometryTopologicalGroup Af _

variable [Nontrivial B] {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
local notation "r" => ht.realPlaneExp a h b hb β.equivFun.symm
local notation "incl" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] (ℝ ⊗[ℚ] B))
local notation "l" => IsFrameLineTwist.lineExp (ht.lineTwist (a := a)) (ht.unit.map incl) β.equivFun.symm

omit [η.IsHaarMeasure] in
theorem IsFrameAdjoint.planeProduct_tube (s : Set (Fin n → ℝ)) (D₀ : Set Kf) :
    (η.prod ρ).map (T) (((K).subtype ⁻¹' ((r) '' s)) ×ˢ D₀) =
      η ((l) '' s) * ρ ((Ψ) ⁻¹' D₀) := by
  have hm : MeasurableEmbedding (T) := (T).toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [hm.map_apply]
  have he : (T) ⁻¹' (((K).subtype ⁻¹' ((r) '' s)) ×ˢ D₀) = ((l) '' s) ×ˢ ((Ψ) ⁻¹' D₀) := by
    ext x
    change (Φ x.1).val ∈ (r) '' s ∧ _ ↔ _
    refine and_congr ?_ Iff.rfl
    exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz,(Φ).injective (Subtype.ext he)⟩,
      fun ⟨z,hz,he⟩ => ⟨z,hz,congrArg (fun y => (Φ y).val) he⟩⟩
  rw [he]
  exact Measure.prod_prod (μ := η) (ν := ρ) _ _

variable [Nonempty ι] {m j : ℕ} (α : Basis (Fin m) ℚ ((ι → D) × D × D))
    (γ : Basis (Fin j) ℚ (rationalLevels θ))
    {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hc : ∀ j, θ (d (some j)) = d (some j)) (hθ : θ.IsSecondKind)
    (i : rationalLevels θ) (hi : b = planeParameter θ i)
    (μ : Measure (planeIsometriesOver θ (d ∘ some) ℝ))
    (μf : Measure (planeIsometriesOver θ (d ∘ some) (FiniteAdeles ℚ)))
    [μ.IsHaarMeasure] [μf.IsHaarMeasure]
local notation "W" => realPlaneSection θ c hc
local notation "cs" => (fun j => (1:ℝ) ⊗ₜ[ℚ] d (some j))
local notation "J" => LinearMap.comp (gramRows e k ℝ) (ContinuousLinearMap.toLinearMap (frameBallSkew σ β.equivFun.symm))

include hθ hi in
theorem IsWeightedGramChart.hasTubeMass (hw : IsWeightedGramChart e k (a:B) f d)
    (u : ι → ℝ ⊗[ℚ] D) (hu : ∀ j, cs j * u j = 1)
    (hν : IsNormalizedPlaneFamily α θ c γ dx dw dy ν) (hη : ht.HasLineBallNormalization a β η)
    {C : Set Gf} {w : ℝ≥0∞} (hf : ht.HasFinitePlaneMass a h b hb ρ (ν i) C w) :
    HasTubeMass (μf C • μ) (dx.prod (dw.prod dy)) n (0,0,1) (W)
      (tubeObservation (J) (planeBlockEntries θ c ℝ u))
      ((μ.prod μf) (planeIsometryDomain θ c)) w (ht.planeMass a h b hb η ρ) := by
  have : (η.prod ρ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : ((η.prod ρ).map (T)).IsHaarMeasure := (T).isHaarMeasure_map _
  have : (μ.prod μf).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : IsFiniteMeasureOnCompacts (ν i) := hν.finite_on_compacts α θ c γ i
  obtain ⟨s,hs⟩ := hν.exists_massScale α θ c hc (fun t => h.units (some t)) hθ γ
    (μ.prod μf) i b hi ((η.prod ρ).map (T))
  refine ⟨s,orbitTubeMap (r) (W),hs.uniform.witness.1,hs.uniform.witness.2.1,hs.mass,
    hw.isTubeChart ht h b hb β.equivFun.symm hc i hi u hu,?_⟩
  obtain ⟨D₀,O,hr,hC,hO,hD,hO',rfl⟩ := hf
  have hs' := hs.uniform
  rw [planeProjection_prod,adelicPlaneInclusion,adelicPlaneFiber] at hs'
  exact hs'.tubeVolume (ht.isOrbitTube h b hb β.equivFun.symm hc i hi dx dw dy) hr hC hO hD hO'
    hη (fun t => ht.planeProduct_tube h b hb η ρ β _ D₀)

end Langlands.Global.WeilSiegel
