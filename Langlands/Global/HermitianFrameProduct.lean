import Langlands.Global.HermitianFrameCoarea

/-! # Compatible product normalizations for the Hermitian frame kernel -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

theorem exists_addHaar_prod_right {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [TopologicalSpace U] [TopologicalSpace W] [IsTopologicalAddGroup U] [IsTopologicalAddGroup W]
    [MeasurableSpace U] [MeasurableSpace W] [BorelSpace U] [BorelSpace W]
    [SecondCountableTopology U] [SecondCountableTopology W] [T2Space U] [T2Space W]
    [LocallyCompactSpace U] [LocallyCompactSpace W]
    (du : Measure U) (η : Measure (U × W)) [du.IsAddHaarMeasure] [η.IsAddHaarMeasure] :
    ∃ dw : Measure W, dw.IsAddHaarMeasure ∧ du.prod dw = η := by
  let dw : Measure W := addHaar
  let : dw.IsAddHaarMeasure := inferInstanceAs (addHaar (G := W)).IsAddHaarMeasure
  let : (du.prod dw).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let k := addHaarScalarFactor η (du.prod dw)
  have hk : 0 < k := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  let : (k • dw).IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul _ hk.ne'
  refine ⟨k • dw, inferInstance, ?_⟩
  calc
    _ = Measure.map Prod.swap ((k • dw).prod du) := Measure.prod_swap.symm
    _ = k • du.prod dw := by rw [Measure.prod_smul_left, Measure.map_smul, Measure.prod_swap]; fun_prop
    _ = η := (isAddLeftInvariant_eq_smul _ _).symm


variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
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

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "P" => (A × σ.realSkew × Aˣ)
local notation "X" => (A × A × A)
variable [IsSimpleRing B]

/-- The two product Haar normalizations and the real change of variables. -/
def IsFrameProductNormalization (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (dv : Measure V) (μ : Measure Xf) (ρ : Measure Y) : Prop :=
  MeasurePreserving (realLevelChart σ a c) (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx)) ∧
  (dx.prod (dx.prod dx)).prod μ = frameHaar b ∧
  MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r)

set_option maxHeartbeats 800000 in
theorem exists_frameProductNormalization (dx : Measure A) (dw : Measure σ.realSkew)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] :
    ∃ dy : Measure Aˣ, dy.IsHaarMeasure ∧ ∃ dv : Measure V, dv.IsAddHaarMeasure ∧
      ∃ μ : Measure Xf, μ.IsAddHaarMeasure ∧ ∃ ρ : Measure Y, ρ.IsAddHaarMeasure ∧
        IsFrameProductNormalization σ a c b dx dw dy dv μ ρ := by
  obtain ⟨dv,hv,dy,hy,hj⟩ := exists_measurePreserving_realLevelChart σ a c dx dw
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dx.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨μ,hμ,he⟩ := exists_addHaar_prod_right (dx.prod (dx.prod dx)) (frameHaar b)
  let : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
  let η := (rectangleMeasure ℚ 1 r).map (joinRow r).symm
  let : η.IsAddHaarMeasure := (joinRow r).symm.isAddHaarMeasure_map (rectangleMeasure ℚ 1 r)
  obtain ⟨ρ,hρ,he'⟩ := exists_addHaar_prod_right dv η
  refine ⟨dy,hy,dv,hv,μ,hμ,ρ,hρ,hj,he,?_⟩
  rw [he']
  have h : MeasurePreserving (joinRow r).symm (rectangleMeasure ℚ 1 r) η :=
    ⟨(joinRow r).symm.continuous.measurable,rfl⟩
  exact h.symm (joinRow r).symm.toHomeomorph.toMeasurableEquiv

set_option maxHeartbeats 800000 in
/-- Extend the finite-disintegration formula from the real unit chart
to all continuous compactly supported tests. -/
theorem IsFrameProductNormalization.kernelLimit
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    {μ : Measure Xf} {ρ : Measure Y} [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] [dv.IsAddHaarMeasure] [μ.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]
    (hn : IsFrameProductNormalization σ a c b dx dw dy dv μ ρ)
    {ν : Y → Measure Xf} [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, SFinite (ν y)]
    (hd : HasContinuousFiberDensity (finiteLevelTuple σ a c) μ ρ ν)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    {L : Submodule ℤ B} [Submodule.IsLattice ℚ L] (ht : IsFrameFourierBox b σ a L)
    {m : ℝ} (hm : 0 ≤ m) :
    IsFrameKernelLimit b σ a c
      (adelicFrameMeasure σ a dx dw dy (ν ∘ finiteRationalTuple σ c) (fun _ => m)) m := by
  have hl := unitChartKernelLimit_of_finite σ a c b dx dw dy ν hn.1 hn.2.1 hn.2.2 hd hm
  let : ∀ t, SFinite ((ν ∘ finiteRationalTuple σ c) t) :=
    fun t => inferInstanceAs (SFinite (ν (finiteRationalTuple σ c t)))
  exact hl.extend σ a c b
    (ae_unit_middle_adelicFrameMeasure σ a dx dw dy (ν ∘ finiteRationalTuple σ c) _)
    ha hσ hdiv ht

end Langlands.Global.WeilSiegel
