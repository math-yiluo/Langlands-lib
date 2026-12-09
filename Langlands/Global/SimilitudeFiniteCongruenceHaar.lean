import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.SimilitudeFiniteLieIndex
import Langlands.Global.SimilitudeTraceNondegenerate

/-! # Finite congruence volumes for trace normalization -/

noncomputable section

open Function MeasureTheory Module Set TensorProduct Topology
open scoped Classical ENNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Global.RationalLattice

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [FiniteDimensional ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : ContinuousAdd Bf := IsModuleTopology.toContinuousAdd Af Bf
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : T2Space Bf :=
  (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.t2Space

attribute [local instance] finiteAdelicBorel
private local instance (σ : AlgebraInvolution ℚ B) : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

private theorem isClosedEmbedding_finiteAdelicScalar :
    IsClosedEmbedding (algebraMap Af Bf) := by
  obtain ⟨p, hp⟩ := (_root_.Algebra.linearMap ℚ B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ B).injective)
  let r : Bf →ₗ[Af] Af := (AlgebraTensorModule.rid ℚ Af Af).toLinearMap.comp (p.baseChange Af)
  have hleft : LeftInverse r (algebraMap Af Bf) := by
    intro a
    have hp₁ : p 1 = 1 := by
      simpa using LinearMap.congr_fun hp (1 : ℚ)
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp [r, hp₁]
  exact hleft.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
    (IsModuleTopology.continuous_of_linearMap (_root_.Algebra.linearMap Af Bf))

private theorem isClosedEmbedding_finiteAdelicUnderlyingUnit (σ : AlgebraInvolution ℚ B) :
    IsClosedEmbedding ((σ.baseChange Af).underlyingUnit :
      σ.FiniteAdelicPoints → Bfˣ) := by
  let τ := σ.baseChange Af
  let scalar : Afˣ →* Bfˣ := AlgebraInvolution.scalarUnits
  have hscalar : IsClosedEmbedding scalar := (isClosedEmbedding_finiteAdelicScalar (B := B)).units_map
  have hτ : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.linear
  let norm (x : Bfˣ) : Bfˣ := x * τ.units x
  have hnorm : Continuous norm := continuous_id.mul <| Units.continuous_iff.mpr
    ⟨hτ.comp Units.continuous_val, hτ.comp Units.continuous_coe_inv⟩
  have hclosed : IsClosed (τ.similitudes : Set (Bfˣ × Afˣ)) := by
    rw [show (τ.similitudes : Set (Bfˣ × Afˣ)) = {x | norm x.1 = scalar x.2}
      from Set.ext τ.mem_similitudes_iff_units]
    exact isClosed_eq (hnorm.comp continuous_fst) (hscalar.continuous.comp continuous_snd)
  have hgraph : (fun x : Bfˣ => (x, norm x)) ∘ τ.underlyingUnit =
      Prod.map id scalar ∘ (Subtype.val : τ.similitudes → Bfˣ × Afˣ) := by
    funext g
    exact Prod.ext rfl ((τ.mem_similitudes_iff_units g.val).mp g.property)
  change IsClosedEmbedding τ.underlyingUnit
  refine IsClosedEmbedding.of_comp (isEmbedding_graph hnorm) ?_
  rw [hgraph]
  exact (IsClosedEmbedding.id.prodMap hscalar).comp hclosed.isClosedEmbedding_subtypeVal

/-- The principal congruence subgroup of a full order is compact and open at each positive level. -/
theorem isCompact_isOpen_congruencePoints (σ : AlgebraInvolution ℚ B) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) :
    IsCompact (σ.congruencePoints Λ N) ∧ IsOpen (σ.congruencePoints Λ N) := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  let X := finiteAdelicClosure (scaledLattice Λ N : Set B)
  have horder : IsCompact (finiteAdelicOrder Λ : Set Bf) := by
    rw [coe_finiteAdelicOrder, ← show (Λ.toAddSubgroup.toIntSubmodule : Set B) = (Λ : Set B)
      from rfl, ← hb, finiteAdelicClosure, closure_intSpan_diagonal, adelicIntegralSpan]
    exact (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ).image
      (IsModuleTopology.continuous_of_linearMap _)
  have hc : IsCompact X := by
    let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
    change IsCompact (finiteAdelicClosure (scaledLattice Λ N : Set B))
    rw [finiteAdelicClosure_scaledLattice Λ hN]
    exact horder.image (continuous_const_smul _)
  have ho : IsOpen X := isOpen_finiteAdelicClosure_scaledLattice hb hN
  let S := (fun x : Bf => x - 1) ⁻¹' X
  have hS : IsCompact S := (Homeomorph.subRight (1 : Bf)).isCompact_preimage.mpr hc
  have hprod : IsCompact (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S)) :=
    hS.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hS)
  have he := σ.isClosedEmbedding_finiteAdelicUnderlyingUnit
  have hc' := (Units.isClosedEmbedding_embedProduct.comp he).isCompact_preimage hprod
  exact ⟨hc', (ho.preimage ((Units.continuous_val.comp he.continuous).sub continuous_const)).inter
    (ho.preimage ((Units.continuous_coe_inv.comp he.continuous).sub continuous_const))⟩

omit [Nontrivial B] [FiniteDimensional ℚ B] in
/-- The squared finite Haar volume normalized by the absolute trace Gram determinant. -/
def finiteCongruenceTraceVolume (σ : AlgebraInvolution ℚ B) (μ : Measure σ.FiniteAdelicPoints)
    {Λ : Subring B} {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (σ.congruenceLieLattice Λ N)) : ℝ≥0∞ :=
  μ (σ.congruencePoints Λ N) ^ 2 *
    ENNReal.ofReal |((traceGramDet (fun i => (b i : B)) : ℚ) : ℝ)|

private theorem congruencePoints_measure_pos_lt_top (σ : AlgebraInvolution ℚ B)
    (μ : Measure σ.FiniteAdelicPoints) [μ.IsHaarMeasure] {Λ : Subring B}
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : 0 < μ (σ.congruencePoints Λ N) ∧ μ (σ.congruencePoints Λ N) < ∞ := by
  obtain ⟨hc, ho⟩ := σ.isCompact_isOpen_congruencePoints Λ hfg hspan hN
  have hne : (σ.congruencePoints Λ N).Nonempty := by
    rw [σ.congruencePoints_eq_orderCongruenceSubgroup Λ hN]
    exact ⟨1, Subgroup.one_mem _⟩
  exact ⟨ho.measure_pos μ hne, hc.measure_lt_top⟩

variable [IsSimpleRing B]

omit [Nontrivial B] in
/-- In a simple algebra the trace weight of a congruence Lie lattice is positive. -/
theorem traceGramWeight_pos (σ : AlgebraInvolution ℚ B) {Λ : Subring B}
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (σ.congruenceLieLattice Λ N)) :
    0 < ENNReal.ofReal |((traceGramDet (fun i => (b i : B)) : ℚ) : ℝ)| :=
  ENNReal.ofReal_pos.mpr (abs_pos.mpr (Rat.cast_ne_zero.mpr
    (σ.traceGramDet_congruenceLieLattice_ne_zero Λ hfg hspan hN b)))

/-- The trace-normalized volume at one positive level determines a finite adelic Haar measure. -/
theorem haar_eq_of_finiteCongruenceTraceVolume_eq (σ : AlgebraInvolution ℚ B)
    (μ μ' : Measure σ.FiniteAdelicPoints) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (σ.congruenceLieLattice Λ N))
    (h : σ.finiteCongruenceTraceVolume μ' b = σ.finiteCongruenceTraceVolume μ b) :
    μ' = μ := by
  obtain ⟨hpos, hfin⟩ := σ.congruencePoints_measure_pos_lt_top μ hfg hspan hN
  obtain ⟨_, hfin'⟩ := σ.congruencePoints_measure_pos_lt_top μ' hfg hspan hN
  let w := ENNReal.ofReal |((traceGramDet (fun i => (b i : B)) : ℚ) : ℝ)|
  have hw : w ≠ 0 := (σ.traceGramWeight_pos hfg hspan hN b).ne'
  have hsquare := (ENNReal.mul_left_inj hw ENNReal.ofReal_ne_top).mp h
  have hvolume : μ' (σ.congruencePoints Λ N) = μ (σ.congruencePoints Λ N) := by
    apply (ENNReal.toReal_eq_toReal_iff' hfin'.ne hfin.ne).mp
    apply (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
    simpa only [ENNReal.toReal_pow] using congrArg ENNReal.toReal hsquare
  let : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace Af
  let : SecondCountableTopology Bf :=
    (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology Bfˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    σ.isClosedEmbedding_finiteAdelicUnderlyingUnit.isEmbedding.secondCountableTopology
  let c := Measure.haarScalarFactor μ' μ
  have hscale : μ' = c • μ := Measure.isMulLeftInvariant_eq_smul μ' μ
  have hc : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj hpos.ne' hfin.ne).mp <| calc
    (c : ℝ≥0∞) * μ (σ.congruencePoints Λ N) = (c • μ) (σ.congruencePoints Λ N) :=
      (Measure.nnreal_smul_coe_apply _ _ _).symm
    _ = μ' (σ.congruencePoints Λ N) := by rw [← hscale]
    _ = 1 * μ (σ.congruencePoints Λ N) := by rw [hvolume, one_mul]
  have hc' : c = 1 := by exact_mod_cast hc
  rw [hscale, hc', one_smul]

end Langlands.Shimura.AlgebraInvolution
