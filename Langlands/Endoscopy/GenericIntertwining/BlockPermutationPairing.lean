import Langlands.Endoscopy.GenericIntertwining.BlockCompactValue

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels MeasureTheory
universe u v

private theorem integral_translate_compact {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (K : Subgroup G)
    (hK : MeasurableSet (K : Set G)) (a : G) (ha : a ∈ K) (f : G → ℂ) :
    ∫ k in (K : Set G), f (a * k) ∂μ = ∫ k in (K : Set G), f k ∂μ := by
  rw [← integral_indicator hK, ← integral_indicator hK, ← integral_mul_left_eq_self
    (μ := μ) ((K : Set G).indicator f) a]
  apply integral_congr_ae
  filter_upwards with k
  by_cases h : k ∈ K
  · exact (Set.indicator_of_mem h _).trans (Set.indicator_of_mem (K.mul_mem ha h) _).symm
  · have hn : a * k ∉ K := fun hk => h (by simpa using K.mul_mem (K.inv_mem ha) hk)
    exact (Set.indicator_of_notMem h _).trans (Set.indicator_of_notMem hn _).symm

private theorem reindex_unit_scalar {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : InnerProductSpace.Core ℂ W) (e : V ≃ₗ[ℂ] W)
    (z : ℂ) (hz : conj z * z = 1) (x y : V) :
    c.inner (e x) (e y) = c.inner (e (z • x)) (e (z • y)) := by
  rw [map_smul, map_smul, c.smul_left, FiniteTensor.InvariantPositiveFormProof.core_inner_smul_right,
    ← mul_assoc, hz, one_mul]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance pairingCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance pairingGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance pairingGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
local notation "P₀" => standard F B
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s
local notation "ι₀" => LinearEquiv.symm (PiTensorProduct.reindex ℂ (fun i => π i) w)

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

theorem residual_conj : conj X.residual = X.residual⁻¹ := by
  have hu (i : Fin B.length) : (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      IsUnitarizable (π i).representation :=
    ⟨(hπ i).1, (hπ i).2.isAdmissible, glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
      (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2⟩
  have hs : conj (RankinSelberg.spectralPoint (T₀).residueCardinality 1) =
      RankinSelberg.spectralPoint (T₀).residueCardinality 1 := by
    rw [← spectralPoint_conj, map_one]
  unfold residual
  rw [map_prod, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  have hc := (unitaryPairFactorConjugationProof.{u,v} p F ψ ν _ _ (π a.1) (π a.2)
    (hu _) (hu _)).1 _ _ (X.presentation.factors a ha).1 (PairTable.swap (X.dual a ha))
  have he : TwoBlock.reciprocal F (X.D a.1 a.2) 1 =
      conj (TwoBlock.reciprocal F (X.L a.1 a.2) 1) := by
    unfold TwoBlock.reciprocal
    rw [hc, ← NormalizedIntertwining.eval_map_conj, hs]
  rw [blockRatio, he, map_div₀, starRingEnd_self_apply, inv_div]

theorem residual_norm : ‖X.residual‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, one_pow]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, X.residual_conj hπ, inv_mul_cancel₀
    (X.residual_ne_zero hπ), Complex.ofReal_one]

end Operators

variable (μ : Measure (GeneralLinear N F.Carrier)) [SFinite μ] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ]

variable (w) in
/-- The target compact pairing, using the original inducing form on tensors
returned to their source order. -/
def permutedPairing (b : InvariantPositiveForm (τ 0))
    (f g : induced T₀ A₀ π' (sp 0)) : ℂ :=
  ∫ k in (K₀ : Set _), b.inner (ι₀ (inducedEval f k)) (ι₀ (inducedEval g k)) ∂μ

omit [SFinite μ] [IsFiniteMeasureOnCompacts μ] in
theorem permutedPairing_eq (b : InvariantPositiveForm (τ 0))
    (f g : induced T₀ A₀ π' (sp 0)) :
    permutedPairing w μ b f g =
      ∫ k in (K₀ : Set _), b.inner ((Q₀).toParabolic.eval (τ 0) (fromPermuted π w 0 f) k)
        ((Q₀).toParabolic.eval (τ 0) (fromPermuted π w 0 g) k) ∂μ := by
  simp only [fromPermuted_eval]
  exact (integral_translate_compact μ K₀ (standard_height F B).compact.measurableSet
    (weyl F B w).rep (weylRepresentative_mem_maximalCompact T₀ B w)
    (fun k => b.inner (ι₀ (inducedEval f k)) (ι₀ (inducedEval g k)))).symm

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

theorem jacquetValue_isometry (b : InvariantPositiveForm (τ 0)) (f g : induced T₀ B π 0) :
    permutedPairing w μ b (X.jacquetValue f) (X.jacquetValue g) =
      ∫ k in (K₀ : Set _), b.inner (inducedEval f k) (inducedEval g k) ∂μ := by
  have h := X.regular_isometry hπ μ b (source F B π 0 f) (source F B π 0 g)
  change (∫ k in (K₀ : Set _), b.inner ((Q₀).toParabolic.eval _
    (X.regularDirect 0 (source F B π 0 f)) k) ((Q₀).toParabolic.eval _
    (X.regularDirect 0 (source F B π 0 g)) k) ∂μ) =
    ∫ k in (K₀ : Set _), b.inner ((P₀).eval _ (source F B π 0 f) k)
      ((P₀).eval _ (source F B π 0 g) k) ∂μ at h
  simp only [regularDirect_apply, Representation.Equiv.symm_apply_apply, source_eval] at h
  exact (permutedPairing_eq μ b _ _).trans h

theorem normalized_isometry {A : InducedMap T₀ B π 0 π' (sp 0)}
    (hA : IsNormalizedValue.{u,v} F ψ ν w π 0 A)
    (b : InvariantPositiveForm (τ 0)) (f g : induced T₀ B π 0) :
    permutedPairing w μ b (A f) (A g) =
      ∫ k in (K₀ : Set _), b.inner (inducedEval f k) (inducedEval g k) ∂μ := by
  obtain ⟨W, rfl⟩ := of_value hπ hA
  refine Eq.trans ?_ (W.jacquetValue_isometry μ hπ b f g)
  apply integral_congr_ae
  filter_upwards with k
  exact reindex_unit_scalar b.toInnerProductCore ι₀ W.residual
    (by rw [W.residual_conj hπ, inv_mul_cancel₀ (W.residual_ne_zero hπ)])
    (inducedEval (W.R.value 0 f) k) (inducedEval (W.R.value 0 g) k)

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
