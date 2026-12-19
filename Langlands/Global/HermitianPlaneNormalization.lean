import Langlands.Global.HermitianPlaneQuotient
import Langlands.Global.SimilitudeDivisionCovolume

/-! # Normalized Haar products for plane quotients -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 160000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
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
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.SlicePoints :=
  ρ.slicePoints_locallyCompactSpace
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  let : SecondCountableTopology ρ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (ρ.realSlice : Set (ρ.Points ℝ))
  let : SecondCountableTopology ρ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology ρ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (ρ.realSlice × ρ.FiniteAdelicPoints))

private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩

private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  IsFrameAdjoint.secondCountable_extendedPlaneStabilizer

namespace IsFrameAdjoint
local notation "Lr" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)
local notation "Lf" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "incl" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)

/-- Leading volume coefficient `2 ^ n` in line coordinates for a skew basis,
with balls parametrized by radius. -/
def HasLineBallNormalization [Nontrivial B] (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
    (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a))) : Prop :=
  HasBallImageVolume ((ht.lineTwist (a := a)).lineExp (ht.unit.map incl) β.equivFun.symm)
    η n (2 ^ n)

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
  {θ : AlgebraInvolution ℚ D} {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D}

/-- Measure of the plane fundamental domain after transporting the line product. -/
def planeMass (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
    (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))) : ℝ≥0∞ :=
  (η.prod ρ).map (ht.linePlaneEquiv a h b hb)
    (LeftCosetSpace.fundamentalDomain (planeDiagonal θ (d ∘ some) b)
      (ht.isDiscrete_planeDiagonal (a := a) h b hb))

variable [IsSimpleRing B]

/-- Separate the common trace scale from the kernel mass. The remaining real
factor has the normalized small ball asymptotic, and the finite factor is
weighted by the corresponding change of basis determinant. -/
theorem exists_normalizedPlaneMass
    (ht : IsFrameAdjoint σ (a:B) τ) (h : IsDiagonalChart τ θ e d) (b : D)
    (hb : b + θ b = d none) {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
    {Q : Type*} [CommGroup Q] [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ} {δ : Measure Q} [T2Space Q] [δ.IsHaarMeasure]
    (hc : HasSliceMultiplierCoordinates τ p j)
    {ν : Measure τ.realSlice} {μ : Measure τ.FiniteAdelicPoints} {m : Measure τ.SlicePoints}
    {c : ℝ} (hd : τ.HasSliceTraceDensity ν c)
    (hm : τ.IsSliceProductHaar ν μ m) (hp : Continuous p) (ho : IsOpenMap p)
    (w : OpenImageKernelWeilData p τ.rationalSliceSubgroup m δ) :
    ∃ (η : Measure Lr) (ρ : Measure Lf), η.IsHaarMeasure ∧ ρ.IsHaarMeasure ∧
      ht.HasLineBallNormalization a β η ∧
      HasFrameLineNormalization a ht β μ ρ (frameMultiplierMass j δ) ∧
      w.rationalQuotientMeasure univ = Real.toNNReal c • ht.planeMass a h b hb η ρ := by
  let := w.kernelHaar
  let := hm.slice_haar
  obtain ⟨ρ,hρ,he,hf⟩ := ht.exists_frameLineFactorization (a := a) hc hm hp ho w
  obtain ⟨η,hη,hD,hball⟩ := (ht.lineTwist (a := a)).exists_lineHaar (ht.unit.map incl) β
  let k := Real.toNNReal (frameLineWeight a ht β)
  have hk : k ≠ 0 := (Real.toNNReal_pos.mpr (frameLineWeight_pos a ht β)).ne'
  refine ⟨η,k • ρ,hη,Measure.IsHaarMeasure.nnreal_smul ρ hk,hball,hf.weighted β,?_⟩
  have hf' : Measurable (ht.linePlaneEquiv a h b hb) :=
    (ht.linePlaneEquiv a h b hb).continuous.measurable
  rw [ht.kernel_plane_mass (a := a) h b hb hc w.rationalCompatible, he,
    frameLineProduct_eq_smul (ht := ht) (a := a) hd β hD,
    Measure.map_smul _ hf'.aemeasurable, Measure.smul_apply]
  rfl

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
