import Langlands.Global.HermitianPlaneNormalization
import Langlands.Global.HermitianPlaneProjection

/-! # Independence of the plane chart for line masses -/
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
open LeftCosetSpace

private theorem mass_map_domain {H K : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
    [IsTopologicalGroup K] [SecondCountableTopology K] [BorelSpace K]
    {Γ : Subgroup H} {Δ : Subgroup K} (f : H ≃ₜ* K) (he : Γ.map f.toMonoidHom = Δ)
    (hd : IsDiscrete (Δ : Set K)) (hg : IsDiscrete (Γ : Set H))
    (μ : Measure H) [μ.IsHaarMeasure] :
    μ.map f (fundamentalDomain Δ hd) = μ (fundamentalDomain Γ hg) := by
  have hc := countable_of_isDiscrete Γ hg
  let E := fundamentalDomain Δ hd
  have hm : MeasurableSet E := measurableSet_fundamentalDomain Δ hd
  have hp : IsFundamentalDomain Γ (f ⁻¹' E) μ := by
    apply IsFundamentalDomain.mk' (f.continuous.measurable hm).nullMeasurableSet
    intro x
    obtain ⟨δ,hδ,hu⟩ := fundamentalDomain_unique Δ hd (f x)
    obtain ⟨γ,hγ,hg⟩ := show (δ : K) ∈ Γ.map f.toMonoidHom from he.symm ▸ δ.property
    change f γ = δ.val at hg
    refine ⟨⟨γ,hγ⟩,?_,?_⟩
    · change f (γ * x) ∈ E
      rw [_root_.map_mul,hg]
      exact hδ
    · intro y hy
      change f (y.val * x) ∈ E at hy
      rw [_root_.map_mul] at hy
      have hy' : f y.val ∈ Δ := he ▸ (show f y.val ∈ Γ.map f.toMonoidHom from ⟨_,y.property,rfl⟩)
      exact Subtype.ext (f.injective ((congrArg Subtype.val (hu ⟨_,hy'⟩ hy)).trans hg.symm))
  rw [Measure.map_apply (show Measurable (fun x => f x) from f.continuous.measurable) hm,
    hp.measure_eq (isFundamentalDomain Γ hg _)]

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
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  IsFrameAdjoint.secondCountable_extendedPlaneStabilizer

namespace IsFrameAdjoint
local notation "Lr" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)
local notation "Lf" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : T2Space Bf := (planeCoefficientCoordinates (D := B) Af).symm.t2Space
private local instance : SecondCountableTopology Bf :=
  (planeCoefficientCoordinates (D := B) Af).secondCountableTopology
private local instance : LocallyCompactSpace Bf :=
  (planeCoefficientCoordinates (D := B) Af).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology Bfˣ := by
  let : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Bfˣ := by
  let : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : LocallyCompactSpace Lf :=
  (isClosed_frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))).locallyCompactSpace
private local instance : SecondCountableTopology Lf := Topology.IsEmbedding.subtypeVal.secondCountableTopology
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
  {θ : AlgebraInvolution ℚ D} {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D}

/-- Mass of a rational line quotient for a product of local measures. -/
def frameLineMass (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))) : ℝ≥0∞ :=
  (η.prod ρ) (frameLineDomain σ a)

/-- A diagonal realization of the line group as a plane stabilizer preserves
its quotient mass, with no finiteness condition on the mass. -/
theorem planeMass_eq_line (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
    (η : Measure Lr) (ρ : Measure Lf) [η.IsHaarMeasure] [ρ.IsHaarMeasure] :
    ht.planeMass a h b hb η ρ = frameLineMass σ a η ρ := by
  have : (η.prod ρ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  exact mass_map_domain (ht.linePlaneEquiv a h b hb)
    (ht.map_frameLineDiagonal_linePlaneEquiv h b hb) (ht.isDiscrete_planeDiagonal h b hb)
    (isDiscrete_frameLineDiagonal σ a) (η.prod ρ)

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
