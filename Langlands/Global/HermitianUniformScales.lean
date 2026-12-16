import Langlands.Global.HermitianLineComparison
import Langlands.Global.UniformOrbitScale

/-! # Uniform rectangle scales at the distinguished frame levels -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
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
local notation "Δ" => MonoidHom.range (frameLineDiagonal σ a)
local notation "J" => adelicFrameSkew σ
local notation "N" => adelicFrameNullGroup σ a
local notation "H" => adelicFrameUnitary σ a
local notation "T" => adelicUnitaryAction σ a
local notation "k" => frameNullInclusion σ a
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup secondCountable_adelicFrameNullGroup
  borel_adelicFrameNullGroup secondCountable_adelicFrameSkew borel_adelicFrameSkew

variable (ha : IsUnit (a:B))
local notation "e" => adelicFrameNullChart σ a ha

theorem continuous_adelicFrameNullChart : Continuous (e) := by
  have h₁ := (frameNullHomeomorph S a₁
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) (realLevel_symmetric σ a)
    (algebraMap ℚ ℝ (2:ℚ)⁻¹) (by norm_num)).continuous.comp
    (continuous_fst : Continuous (@Prod.fst (frameNullGroup S a₁) (frameNullGroup W a₂)))
  have h₂ := (frameNullHomeomorph W a₂
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
    (by rw [AlgebraInvolution.baseChange_tmul,show σ a = a from sub_eq_zero.mp a.property])
    (algebraMap ℚ Af (2:ℚ)⁻¹) (by rw [← map_add,show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num,map_one])).continuous.comp
    (continuous_snd : Continuous (@Prod.snd (frameNullGroup S a₁) (frameNullGroup W a₂)))
  exact (h₁.fst.prodMk h₂.fst).prodMk ((h₁.snd.fst.prodMk h₂.snd.fst).prodMk
    (h₁.snd.snd.prodMk h₂.snd.snd))

variable (ρ : Measure (adelicFrameLineGroup σ a)) (dp : Measure ((ℝ ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (ds : Measure (adelicFrameSkew σ)) [ρ.IsHaarMeasure]
    [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] [SFinite ds]
local notation "η" => adelicFrameNullMeasure σ a ha ρ dp ds

/-- The triangular measure is nonzero and finite on compact sets. -/
theorem adelicFrameNullMeasure_regular_bounds : η ≠ 0 ∧ IsFiniteMeasureOnCompacts η := by
  unfold adelicFrameNullMeasure triangularGroupMeasure
  constructor
  · rw [Measure.map_ne_zero_iff (e).symm.measurable.aemeasurable]
    exact NeZero.ne _
  · constructor
    intro C hC
    rw [(e).symm.map_apply,← MeasurableEquiv.image_eq_preimage_symm]
    exact (hC.image (continuous_adelicFrameNullChart σ a ha)).measure_lt_top

variable [IsSimpleRing B]
variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
variable (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure (adelicFrameUnitary σ a)) [μ.IsHaarMeasure]
include h ha hσ hdiv

/-- A continuous injective parametrization of the full stabilizer gives a
scale valid on every measurable rectangle at that level. -/
theorem IsNormalizedFrameFamily.uniformScale (i : rationalLevels σ)
    {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G]
    (j : G →* H) (κ : Measure G) [IsFiniteMeasureOnCompacts κ] [κ.IsMulRightInvariant]
    (hκ : κ ≠ 0) (hj : Continuous j) (hi : Function.Injective j)
    (hr : ∀ y, y ∈ j.range ↔ frameOrbitProjection σ a T i y =
      frameDiagonal (frameRepresentative σ a i).val) :
    ∃ s, HasUniformOrbitScale j (frameOrbitProjection σ a T i) μ κ (ξ i) s := by
  have hf := hasFiniteFrameStabilizerVolume σ a ha hσ hdiv
  have := h.frame_rightInvariant σ a c b ha hσ hdiv (hf 0) (hf a) μ
  have := h.finite_fiber b σ a dx dw dy ν c ha hσ hdiv i
  apply exists_uniformOrbitScale j _ μ κ _ (NeZero.ne _) hκ (h.adelic_ne_zero σ a c b hσ hdiv i)
    hj hi (continuous_adelicUnitaryAction σ a _) (h.ae_adelicFrameOrbit σ a c b ha hσ hdiv i)
  · intro g y
    exact unitaryFrameProjection_coset σ a i ⟨j g,(hr _).mp ⟨g,rfl⟩⟩ y
  · intro y z hyz
    obtain ⟨u,hu⟩ := unitaryFrameProjection_fiber σ a i y z hyz
    obtain ⟨x,hx⟩ := (hr u.val).mpr u.property
    exact ⟨x,by rw [hx,← hu]⟩
  · exact fun g => ⟨T g,h.action_preserves_fiber σ a i c b ha hσ hdiv g,
      fun y => unitaryFrameProjection_mul σ a i y g⟩

theorem IsNormalizedFrameFamily.null_uniformScale :
    ∃ s, HasUniformOrbitScale k (frameOrbitProjection σ a T 0) μ η (ξ 0) s := by
  have := frameLine_rightInvariant σ a ha hdiv ρ
  obtain ⟨_,hr,_⟩ := adelicFrameNullMeasure_invariant σ a ha ρ dp ds
  obtain ⟨hp,hf⟩ := adelicFrameNullMeasure_regular_bounds σ a ha ρ dp ds
  let : LocallyCompactSpace (frameNullGroup S a₁) := (isClosed_frameNullGroup S a₁).locallyCompactSpace
  let : LocallyCompactSpace (frameNullGroup W a₂) := (isClosed_frameNullGroup W a₂).locallyCompactSpace
  exact h.uniformScale σ a ha c b hσ hdiv μ 0 k η hp (continuous_frameNullInclusion σ a)
    (frameNullInclusion_injective σ a) (frameNullInclusion_range σ a ha)

variable (t : rationalLevels σ) (ht : IsUnit (t:B))
local notation "K" => adelicFrameStabilizer σ t t
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range (frameUnitaryDiagonal σ t))

theorem IsNormalizedFrameFamily.plane_uniformScale (κ : Measure K) [κ.IsHaarMeasure]
    {v : ℝ≥0∞} (hv : HasFiniteDomainMass Γ κ v) :
    ∃ s, HasUniformOrbitScale (framePlaneInclusion σ a t ht)
      (frameOrbitProjection σ a T a) μ κ (ξ a) s := by
  let : SecondCountableTopology (adelicFrameUnitary σ t) := inferInstance
  let : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace K := (isClosed_adelicFrameStabilizer σ t t).locallyCompactSpace
  have := hv.rightInvariant _ (isDiscrete_rationalFrameStabilizer σ t t) κ
  exact h.uniformScale σ a ha c b hσ hdiv μ a _ κ (NeZero.ne _) (continuous_framePlaneInclusion σ a t ht)
    (framePlaneInclusion_injective σ a t ht) (framePlaneInclusion_range σ a t ht ha)

end Langlands.Global.WeilSiegel
