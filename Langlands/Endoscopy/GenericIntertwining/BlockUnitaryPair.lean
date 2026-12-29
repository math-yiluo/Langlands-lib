import Langlands.Endoscopy.GenericIntertwining.BlockPermutationPairing
import Langlands.Analysis.Local.OpenKernelQuotientCount

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels MeasureTheory
open QuotientIntegration _root_.Topology
universe u v

private theorem extend_compact_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) (ho : IsOpen (K : Set G))
    [MeasurableSpace K] [BorelSpace K] (m : Measure K) [m.IsHaarMeasure] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ ∀ f : G → ℂ,
      (∫ k : K, f k ∂m) = ∫ k in (K : Set G), f k ∂μ := by
  have hj : IsOpenEmbedding K.subtype := ho.isOpenEmbedding_subtypeVal
  let : SecondCountableTopology K := hj.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace K := hj.locallyCompactSpace
  let μ := haarRescaleAtOpenEmbedding K.subtype hj Measure.haar m
  refine ⟨μ, inferInstance, fun f => ?_⟩
  have he : μ.comap K.subtype = m := comap_haarRescaleAtOpenEmbedding K.subtype hj Measure.haar m
  have hr : Set.range K.subtype = (K : Set G) := Subtype.range_coe
  have hm : m.map K.subtype = μ.restrict K := by
    rw [← he, hj.measurableEmbedding.map_comap, hr]
  rw [← hm, hj.measurableEmbedding.integral_map]
  rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance unitaryPairCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance unitaryPairMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance unitaryPairBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance unitaryCompactMeasurable (n : ℕ) : MeasurableSpace (maximalCompact T₀ n) := borel _
local instance unitaryCompactBorel (n : ℕ) : BorelSpace (maximalCompact T₀ n) := ⟨rfl⟩
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s
local notation "ι₀" => LinearEquiv.symm (PiTensorProduct.reindex ℂ (fun i => π i) w)

variable (π w) in
/-- Read the output of the inverse permutation in the original induced space. -/
def backValue (C : InducedMap T₀ A₀ π' 0 (permutedBlocks (B := A₀) w⁻¹ π') (permutedParameter w⁻¹ 0)) :
    induced T₀ A₀ π' (sp 0) →ₗ[ℂ] induced T₀ B π 0 :=
  (inducedIdentityInv π 0 (inv_mul_cancel w)).comp C.toLinearMap

namespace Operators
variable (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
    (π i).representation)
    {A : InducedMap F.canonicalTopologicalData B π 0 (permutedBlocks w π) (permutedParameter w 0)}
    {C : InducedMap F.canonicalTopologicalData (permutedShape B w) (permutedBlocks w π) 0
      (permutedBlocks (B := permutedShape B w) w⁻¹ (permutedBlocks w π)) (permutedParameter w⁻¹ 0)}
    (hA : IsNormalizedValue.{u,v} F ψ ν w π 0 A)
    (hC : IsNormalizedValue.{u,v} F ψ ν (B := permutedShape B w) w⁻¹ (permutedBlocks w π) 0 C)
include hπ hA

theorem normalized_bijective : Function.Bijective A :=
  (unitaryIsomorphism.{u,v} p F ψ ν N B π (fun i =>
    ⟨(hπ i).1, (hπ i).2.isAdmissible, glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
      (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2⟩) w 0 (by simp)).2 _ hA

include hC in
theorem normalized_back : Function.LeftInverse (backValue π w C) A ∧
    Function.RightInverse (backValue π w C) A := by
  obtain ⟨X, rfl⟩ := of_value hπ hA
  obtain ⟨Y, rfl⟩ := of_value (B := A₀) (π := π') (w := w⁻¹) (fun i => hπ (w⁻¹ i)) hC
  obtain ⟨Z, _⟩ := exists_of_tempered.{u,v} ν (w⁻¹ * w) hπ
  have hc := value_eq_comp_of_normalized.{u,v} normalizedCocycle
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible⟩) X.presentation.normalized
    Y.presentation.normalized Z.presentation.normalized X.presentation.regular
    Y.presentation.regular Z.presentation.regular
  have hr : Z.residual = 1 := by simp [residual, permutationInversions_id_eq_empty]
  have hz := Z.jacquetValue_one (inv_mul_cancel w)
  rw [jacquetValue, hr, one_smul] at hz
  have he := hc.symm.trans hz
  have hl : Function.LeftInverse (backValue π w (Y.R.value 0)) (X.R.value 0) := fun f =>
    (congrArg (inducedIdentityInv π 0 (inv_mul_cancel w))
      (congrArg (fun L => L f) he)).trans (inducedIdentityInv_inducedIdentity π 0 (inv_mul_cancel w) f)
  exact ⟨hl, hl.rightInverse_of_surjective (normalized_bijective hπ hA).2⟩

variable (m : Measure (maximalCompact F.canonicalTopologicalData N)) [m.IsHaarMeasure]

theorem normalized_compact (b : InvariantPositiveForm (τ 0)) (f g : induced T₀ B π 0) :
    (∫ k : K₀, b.inner (ι₀ (inducedEval (A f) k)) (ι₀ (inducedEval (A g) k)) ∂m) =
    ∫ k : K₀, b.inner (inducedEval f k) (inducedEval g k) ∂m := by
  have ho : IsOpen (K₀ : Set (GeneralLinear N F.Carrier)) := (maximalCompactOpen T₀ (N := N)).isOpen
  obtain ⟨μ, hμ, he⟩ := extend_compact_haar K₀ ho m
  exact (he (fun k => b.inner (ι₀ (inducedEval (A f) k)) (ι₀ (inducedEval (A g) k)))).trans
    ((normalized_isometry μ hπ hA b f g).trans (he (fun k =>
      b.inner (inducedEval f k) (inducedEval g k))).symm)

include hC in
theorem normalized_adjoint (b : InvariantPositiveForm (τ 0))
    (f : induced T₀ B π 0) (g : induced T₀ A₀ π' (sp 0)) :
    (∫ k : K₀, b.inner (ι₀ (inducedEval (A f) k)) (ι₀ (inducedEval g k)) ∂m) =
    ∫ k : K₀, b.inner (inducedEval f k) (inducedEval (backValue π w C g) k) ∂m := by
  have h := normalized_compact hπ hA m b f (backValue π w C g)
  rw [(normalized_back hπ hA hC).2 g] at h
  exact h

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
