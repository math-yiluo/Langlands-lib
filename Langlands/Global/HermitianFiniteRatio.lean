import Langlands.Global.HermitianPlaneDensity

/-! # Comparison of line covolumes from finite orbit ratios -/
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
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup secondCountable_adelicFrameNullGroup
  borel_adelicFrameNullGroup secondCountable_adelicFrameSkew borel_adelicFrameSkew

variable (ha : IsUnit (a:B))
local notation "Uf" => extendedFrameUnitary σ a Af
local notation "q₀" => frameFiniteProjection σ a (0,1,0)
local notation "q₁" => frameFiniteProjection σ a (1,0,0)
variable (ρ : Measure (frameLineGroup (σ.baseChange Af) (finiteLevel σ a)))
    (dp : Measure (Af ⊗[ℚ] B)) (ds : Measure (frameSkew (σ.baseChange Af)))
    [IsSimpleRing B] (t : rationalLevels σ) (ht : IsUnit (t:B))
local notation "K" => adelicFrameStabilizer σ t t
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range (frameUnitaryDiagonal σ t))
local notation "j" => framePlaneInclusion σ a t ht
local notation "h₁" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "L₁" => frameLineGroup S (realLevel σ a)
local notation "L₂" => frameLineGroup W (finiteLevel σ a)

/-- A finite ratio realized by a compact subgroup, recording its restriction
to the common plane and allowing any normalized frame family. -/
def HasFiniteFrameRatio (D : Set K) (x : ℝ) : Prop :=
  ∃ (r d : ℕ) (c : Basis (Fin r) ℚ (rationalLevels σ)) (b : Basis (Fin d) ℚ (B × B × B))
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) (C : Subgroup Uf),
    dx.IsAddHaarMeasure ∧ dw.IsAddHaarMeasure ∧ dy.IsHaarMeasure ∧
    IsNormalizedFrameFamily σ a c b dx dw dy ν ∧ IsCompact (C : Set Uf) ∧
    (ν a (q₁ '' C)).toReal ≠ 0 ∧ ((fun g : K => (j g).2) ⁻¹' (C : Set Uf)) = D ∧
    frameFiniteRatio σ a ha ρ dp ds ν C = x

private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
private local instance : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bfˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Bfˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : LocallyCompactSpace (frameSkew W) := (isClosed_frameSkew W).locallyCompactSpace
private local instance : SecondCountableTopology L₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology L₂ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology (frameSkew W) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace L₁ := (isClosed_frameLineGroup S (realLevel σ a)).locallyCompactSpace
private local instance : LocallyCompactSpace L₂ := (isClosed_frameLineGroup W (finiteLevel σ a)).locallyCompactSpace

variable {σ a ha ρ dp ds t ht} {x : ℝ} {D : Set (adelicFrameStabilizer σ t t)}
    [ρ.IsHaarMeasure] [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure]
    {τ : AlgebraInvolution ℚ B} {m : ℕ}
local notation "E" => (Fin m → ℝ)

/-- Normalize the real line Haar measure in the skew coordinates transported
to the twist. The resulting plane density depends on the coefficient only
through the finite data and the relative scale. -/
theorem HasFiniteFrameRatio.exists_scale (h : HasFiniteFrameRatio σ a ha ρ dp ds t ht D x)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (tw : IsFrameLineTwist σ a τ) (β : Basis (Fin m) ℝ σ.realSkew)
    (dp₁ : Measure A) (ds₁ : Measure σ.realSkew) [dp₁.IsAddHaarMeasure] [ds₁.IsAddHaarMeasure]
    (κ : Measure K) [κ.IsHaarMeasure] {v : ℝ≥0∞} (hv : HasFiniteDomainMass Γ κ v) :
    ∃ μ : Measure L₁, μ.IsHaarMeasure ∧
      (tw.lie h₁).HasExponentialDensity μ τ.realSkewTraceForm
        (Real.sqrt |(τ.realSkewTraceForm.toMatrix (tw.lineBasis h₁ β)).det|)⁻¹ ∧
      ∃ r, HasFrameLineScale σ a t ha ht (μ.prod ρ) (dp₁.prod dp) (ds₁.prod ds) κ r ∧
        HasRelativeOrbitDensity (framePlaneBallMass σ t β.equivFun.symm κ D) (finrank ℝ (E × A × E))
          (2 ^ m * frameNullAddFactor S β.equivFun.symm dp₁ ds₁ * x) r := by
  obtain ⟨_,_,c,b,dx,dw,dy,ν,C,hx,hw,hy,hf,hC,hν,rfl,rfl⟩ := h
  obtain ⟨μ,hμ,hd,hv₁⟩ := tw.exists_nullBallVolume h₁ β
  refine ⟨μ,hμ,hd,?_⟩
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite ρ := inferInstance
  have : SigmaFinite ds := inferInstance
  have : (μ.prod ρ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : (dp₁.prod dp).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (ds₁.prod ds).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact hf.plane_density σ a ha ρ dp ds μ dp₁ ds₁ c b hσ hdiv t ht β.equivFun.symm κ hv
    (tw.lineExp_variation h₁ β.equivFun.symm) (tw.lineExp_nhds h₁ β.equivFun.symm) (hv₁ dp₁ ds₁ inferInstance inferInstance) C hC hν

variable {a' : rationalLevels σ} {ha' : IsUnit (a':B)}
    {ρ' : Measure (frameLineGroup (σ.baseChange Af) (finiteLevel σ a'))}
    [ρ'.IsHaarMeasure] {τ' : AlgebraInvolution ℚ B}
local notation "h₂" => ha'.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "L₁'" => frameLineGroup S (realLevel σ a')

/-- Equal nonzero finite ratios with identical restrictions on one common
plane give equal rational line masses in the transported skew bases. -/
theorem HasFiniteFrameRatio.line_mass_eq (h : HasFiniteFrameRatio σ a ha ρ dp ds t ht D x)
    (h' : HasFiniteFrameRatio σ a' ha' ρ' dp ds t ht D x) (hx : x ≠ 0)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (tw : IsFrameLineTwist σ a τ) (tw' : IsFrameLineTwist σ a' τ') (β : Basis (Fin m) ℝ σ.realSkew) :
    ∃ (μ : Measure L₁) (μ' : Measure L₁'), μ.IsHaarMeasure ∧ μ'.IsHaarMeasure ∧
      (tw.lie h₁).HasExponentialDensity μ τ.realSkewTraceForm
        (Real.sqrt |(τ.realSkewTraceForm.toMatrix (tw.lineBasis h₁ β)).det|)⁻¹ ∧
      (tw'.lie h₂).HasExponentialDensity μ' τ'.realSkewTraceForm
        (Real.sqrt |(τ'.realSkewTraceForm.toMatrix (tw'.lineBasis h₂ β)).det|)⁻¹ ∧
      (μ.prod ρ) (frameLineDomain σ a) = (μ'.prod ρ') (frameLineDomain σ a') := by
  let dp₁ : Measure A := Measure.addHaar
  let ds₁ : Measure σ.realSkew := Measure.addHaar
  have : dp₁.IsAddHaarMeasure := by unfold dp₁; infer_instance
  have : ds₁.IsAddHaarMeasure := by unfold ds₁; infer_instance
  obtain ⟨κ,v,hκ,hv,_⟩ := exists_framePlane_mass σ t ht hσ hdiv
  obtain ⟨μ,hμ,hd,r,hr,hD⟩ := h.exists_scale hσ hdiv tw β dp₁ ds₁ κ hv
  obtain ⟨μ',hμ',hd',s,hs,hD'⟩ := h'.exists_scale hσ hdiv tw' β dp₁ ds₁ κ hv
  have he := hD.unique hD' (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (frameNullAddFactor_pos S β.equivFun.symm dp₁ ds₁).ne') hx)
  subst s
  have : SigmaFinite ρ := inferInstance
  have : SigmaFinite ρ' := inferInstance
  have : SigmaFinite ds := inferInstance
  have : (μ.prod ρ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : (μ'.prod ρ').IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : (dp₁.prod dp).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (ds₁.prod ds).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact ⟨μ,μ',hμ,hμ',hd,hd',hr.line_mass_eq hs hσ hdiv hv⟩

end Langlands.Global.WeilSiegel
