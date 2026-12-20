import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair
import Langlands.Covering.KazhdanPatterson.KPCompactPowerMatch
import Langlands.Covering.KazhdanPatterson.KPCompactCharacterDetection
import Langlands.Covering.KazhdanPatterson.KPEllipticTraceTest
import Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair

/-! # Positive matching pairs from translated compact characters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear BaseChange HarmonicAnalysis AffineGeneric ValuativeRel LocalField
  EllipticTrace Hecke
open NormalizedTwoCocycle.Extension (projection inl)
open scoped ComplexOrder
attribute [local instance] trivialCoefficientAction
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private affine_det from Langlands.Covering.KazhdanPatterson.KPAffineMatching
open private KPTracePlace.factor_tame from Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair

namespace KPTracePlace
variable {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c)

/-- One pair works for all open central characters and all local covering terms. -/
def HasPositivePair : Prop :=
  ∃ x : p.Test, p.Matches x ∧ 0 < p.linear x ∧ ∀ a : p.Term, 0 ≤ p.cover a x

private theorem scalar_sum (l : SchwartzBruhat p.Lin) :
    Character.distribution p.μ p.π.representation p.hs.isAdmissible (rootSum n l) =
      (n : ℂ) * Character.distribution p.μ p.π.representation p.hs.isAdmissible l := by
  have hcard : Fintype.card (rootsOfUnity n p.F) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).card_rootsOfUnity
  unfold rootSum
  rw [map_sum]
  have he (a : rootsOfUnity n p.F) : p.ω a.val⁻¹ = 1 := by rw [map_inv,p.hω a,inv_one]
  simp only [← map_inv, distribution_leftTranslate_of_scalar p.μ p.π.representation
    p.hs.isAdmissible _ _ (p.hact _), he, Units.val_one, one_mul, Finset.sum_const,
    Finset.card_univ,hcard,nsmul_eq_mul]

private theorem normalize (μ : Measure (Subgroup.center p.E)) [μ.IsHaarMeasure]
    (ft : SchwartzBruhat p.E) :
    ∃ b : ℂ, 0 < b ∧ ∀ χ : Subgroup.center p.E →* ℂˣ,
      centerAverage p.νZ χ ⇑(b • ft) = centerAverage μ χ ft := by
  have hZ : IsClosed (Subgroup.center p.E : Set p.E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center p.E) := hZ.locallyCompactSpace
  have : SecondCountableTopology p.E := localSplit_secondCountableTopology p.G p.D
  have : SecondCountableTopology (Subgroup.center p.E) :=
    _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let a := Measure.haarScalarFactor μ p.νZ
  have ha : 0 < a := Measure.haarScalarFactor_pos_of_isHaarMeasure μ p.νZ
  refine ⟨((a : ℝ) : ℂ), Complex.zero_lt_real.mpr ha, ?_⟩
  intro χ
  exact (kpTrace_centerAverage_rescale p.νZ a χ ft).trans (by
    rw [show a • p.νZ = μ from (Measure.isMulLeftInvariant_eq_smul μ p.νZ).symm])

end KPTracePlace
open scoped KPTracePlace

def KPTracePositivePairStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c),
    residueNormalizedAbsoluteValue p.F (n : p.F) = 1 →
    ∀ φ : SchwartzBruhat p.Lin, IsTranslatedPower n φ →
    Character.distribution p.μ p.π.representation p.hs.isAdmissible φ ≠ 0 → p.HasPositivePair

theorem kpTracePositivePair : KPTracePositivePairStatement := by
  intro m n _ c p habs φ hφ ht
  obtain ⟨J,q,f,l,hjo,hjc,hj,hf,hl,he,hvf,hvl,rfl⟩ := hφ
  have hk : (n : Residue p.F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hA (a : rootsOfUnity n p.F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨S,ho,hc,hs,hi,hs'⟩ := kpAffineSplitting p.G p.D hA hk
  let ft := kpAffinePullback S ho hc p.D.continuous_projection f
  obtain ⟨μ,hμ,hm⟩ := kpCentralMatching_of_orbital (Nat.succ_pos m) p.hn p.hζ p.K p.H c
    p.hH p.diagonal p.D p.μZ
  have hd : ∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage p.G n := by
    intro y hy
    have h : y ∈ S := Classical.byContradiction fun hz => hy (kpAffinePullback.of_notMem hz _)
    apply affine_det hk
    rw [← hs]
    exact Subgroup.mem_map_of_mem _ h
  have hmatch := hm p.ε (rootSum n l) ft hd
    (kpCompactPowerMatch p.hn p.hζ p.K p.H c p.hH p.diagonal habs hi hs' p.ε hjc hj hf hl he hvf hvl)
  obtain ⟨b,hb,heq⟩ := p.normalize μ ft
  refine ⟨(rootSum n l,b • ft),?_,?_,?_⟩
  · intro ω hω χ hε hχ x hx
    have h := hmatch ω hω χ hε hχ x hx
    rw [← heq χ] at h
    exact h
  · change 0 < p.factor * Character.distribution p.μ p.π.representation p.hs.isAdmissible (rootSum n l)
    rw [p.scalar_sum, ← mul_assoc,KPTracePlace.factor_tame p habs]
    have hdiv := kpCenterDegree_dvd (m+1) n c
    have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdiv) (Nat.pos_of_dvd_of_pos hdiv (NeZero.pos n))
    exact mul_pos (by exact_mod_cast hpos) ((kpCompactCharacterDetection p.μ J hjo hjc l hl
      p.π.representation p.hs.isAdmissible).2 q ht)
  · intro a
    obtain ⟨hj',hc',hf'⟩ := kpAffinePullback.character_inter S ho hc p.D.continuous_projection hjo hf
    change 0 ≤ Character.distribution p.ν a.L.obj.representation a.ha (b • ft)
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hb.le (kpCompactCharacterDetection p.ν _ hj' hc' ft hf'
      a.L.obj.representation a.ha).1

#check KPTracePositivePairStatement
end Langlands.KazhdanPatterson
