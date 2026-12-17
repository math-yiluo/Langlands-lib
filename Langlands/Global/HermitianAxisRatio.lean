import Langlands.Global.HermitianAxisPositive

/-! # A common nonzero projected mass ratio for two rational coefficients -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel
open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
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
local notation "W" => σ.baseChange Af
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

/-- A rational unit coefficient viewed as a unit of the finite algebra. -/
def finiteFrameUnit (ha : IsUnit (a : B)) : Bfˣ :=
  (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)).unit

variable [IsSimpleRing B] (ha : IsUnit (a : B))
    {I : AddSubgroup (Af ⊗[ℚ] B)} (H : IsFrameCongruenceLevel (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)) I)
local notation "u" => finiteFrameUnit σ a ha

/-- Real mass of the finite inverse projection of a congruence subgroup. -/
def FrameAxis.projectionMass (s : FrameAxis) (ν : rationalLevels σ → Measure Xf) : ℝ :=
  (ν (s.index σ a) (frameFiniteProjection σ a s.vector '' frameCongruenceSubgroup H)).toReal

variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ)) (b : Basis (Fin d) ℚ (B × B × B))
local notation "L" => LinearMap.toAddMonoidHom (traceLevelLinear σ c Af)

theorem FrameAxis.orbitMass_eq_projectionMass (s : FrameAxis) (ξ : (Fin r → Af) → Measure Xf) :
    s.orbitMass (a := u) H L ξ = s.projectionMass σ a H (ξ ∘ finiteRationalTuple σ c) := by
  have he : s.level (u).val = finiteLevel σ (s.index σ a) := by
    cases s
    · rfl
    · simp [FrameAxis.level,FrameAxis.index,finiteLevel]
  have hl : L (s.level (u).val) = finiteRationalTuple σ c (s.index σ a) := by
    rw [he]
    exact funext (traceLevelTuple_rational σ c Af _)
  rw [FrameAxis.orbitMass,hl,s.orbit_eq_inv_image]
  rfl

variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy dy' : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν ν' : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    (a' : rationalLevels σ) (ha' : IsUnit (a':B))
    (K : IsFrameCongruenceLevel (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a':B)) I)
    {t e : Af} {w : (Af ⊗[ℚ] B)ˣ} {J J' : ℕ → AddSubgroup (Af ⊗[ℚ] B)}
local notation "u'" => finiteFrameUnit σ a' ha'
open FrameAxis

/-- In normalized families with common coordinates the ratio of the projected
masses is independent of the coefficient under a complementary twist. -/
theorem IsNormalizedFrameFamily.projection_ratio_eq
    (hn : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hn' : IsNormalizedFrameFamily σ a' c b dx dw dy' ν')
    (h : IsComplementFrameTwist W u u' w e I)
    (hf : IsFrameFiltrationAt W u t e I J) (hf' : IsFrameFiltrationAt W u' t e I J')
    (hc : IsCompact (I : Set Bf)) (ho : IsOpen (I : Set Bf)) :
    middle.projectionMass σ a H ν / first.projectionMass σ a H ν =
      middle.projectionMass σ a' K ν' / first.projectionMass σ a' K ν' := by
  obtain ⟨_,μ,ρ,ξ,_,hμ,hρ,_,hξ,hd,rfl⟩ := hn
  obtain ⟨_,μ',ρ',ξ',_,hμ',hρ',_,hξ',hd',rfl⟩ := hn'
  have hk (s : FrameAxis) : IsCompact (s.orbit (a := u') K) :=
    (isCompact_frameCongruenceSubgroup K (u').isUnit hc ho).image
      (continuous_frameUnitary_eval W (u').val s.vector)
  have he := orbitMass_ratio_eq σ c h H K hf hf' hc ho hk (μ := μ) (ρ := ρ) (ν := ξ)
    (μ' := μ') (ρ' := ρ') (ν' := ξ') hd hd'
  rwa [middle.orbitMass_eq_projectionMass σ a ha H c,first.orbitMass_eq_projectionMass σ a ha H c,
    middle.orbitMass_eq_projectionMass σ a' ha' K c,first.orbitMass_eq_projectionMass σ a' ha' K c] at he

/-- A common positive ratio for the two weighted congruence subgroups. -/
theorem exists_commonFrameProjectionRatio (hσ : σ.IsSecondKind) (hdiv : ∀ z : B, z ≠ 0 → IsUnit z)
    (h : IsComplementFrameTwist W u u' w e I)
    (hf : IsFrameFiltrationAt W u t e I J) (hf' : IsFrameFiltrationAt W u' t e I J')
    (hc : IsCompact (I : Set Bf)) (ho : IsOpen (I : Set Bf)) :
    ∃ x : ℝ, 0 < x ∧ HasFrameProjectionRatio σ a H x ∧ HasFrameProjectionRatio σ a' K x := by
  let l := Module.finBasis ℚ (rationalLevels σ)
  let p := Module.finBasis ℚ (B × B × B)
  let du : Measure A := Measure.addHaar
  let ds : Measure σ.realSkew := Measure.addHaar
  have : du.IsAddHaarMeasure := by unfold du; infer_instance
  have : ds.IsAddHaarMeasure := by unfold ds; infer_instance
  obtain ⟨dy,hdy,ν,hn⟩ := exists_normalizedFrameFamily σ a l p (dx := du) (dw := ds) ha hσ hdiv
  obtain ⟨dy',hdy',ν',hn'⟩ := exists_normalizedFrameFamily σ a' l p (dx := du) (dw := ds) ha' hσ hdiv
  have hp (s : FrameAxis) : 0 < s.projectionMass σ a H ν := by
    have hz := hn.axis_pos σ a l p ha hσ hdiv H hc ho s
    rw [s.orbit_eq_inv_image] at hz
    exact hz
  have he := hn.projection_ratio_eq σ a ha H l p a' ha' K hn' h hf hf' hc ho
  exact ⟨_,div_pos (hp middle) (hp first),
    ⟨_,_,l,p,du,ds,dy,ν,inferInstance,inferInstance,hdy,hn,rfl⟩,
    ⟨_,_,l,p,du,ds,dy',ν',inferInstance,inferInstance,hdy',hn',he.symm⟩⟩

end Langlands.Global.WeilSiegel
