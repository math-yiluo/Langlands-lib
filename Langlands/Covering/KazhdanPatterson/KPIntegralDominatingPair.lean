import Langlands.Covering.KazhdanPatterson.KPTracePlaceDeterminant
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularProduct

/-! # Matching pairs with integral covering traces -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTracePlace
open MeasureTheory Filter _root_.Topology HarmonicAnalysis JacquetLanglands BaseChange
open Hecke.TestFunction
open NormalizedTwoCocycle.Extension (projection projection_surjective)
attribute [local instance] trivialCoefficientAction

private theorem small_unit {G ι : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : ι → SmoothRep.{0,0,0} ℂ G)
    (hρ : ∀ j, (ρ j).IsAdmissible) (f : SchwartzBruhat G) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (g : SchwartzBruhat G) (d : ι → ℕ), (∀ y, g y ≠ 0 → y ∈ U) ∧
      (∀ j, Character.distribution μ (ρ j).representation (hρ j) g = (d j : ℂ)) ∧
      ∀ j, Character.distribution μ (ρ j).representation (hρ j) f ≠ 0 → d j ≠ 0 := by
  classical
  obtain ⟨L,_,hL⟩ := compactOpenSubgroupBasis G _ hU
  obtain ⟨K,hKL,hK,hf⟩ := commonCompactOpenBiInvariance G {f} L
  let u := (μ.real (K : Set G) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨K.isOpen.measure_ne_zero μ ⟨1,K.one_mem⟩,hK.measure_lt_top.ne⟩)
  refine ⟨u⁻¹ • subgroupIndicator K hK, fun j => Module.finrank ℂ
    (fixedVectors (ρ j).representation K.toSubgroup), ?_, ?_, ?_⟩
  · intro y hy
    by_cases h : y ∈ K
    · exact hL (hKL h)
    · exact (hy (show u⁻¹ • (subgroupIndicator K hK y) = 0 from by
        rw [show subgroupIndicator K hK y = 0 from Set.indicator_of_notMem h _,smul_zero])).elim
  · intro j
    rw [map_smul,smul_eq_mul,Character.distribution_subgroupIndicator μ (ρ j).representation (hρ j) K hK,
      inv_mul_cancel_left₀ hu]
  · intro j hne hz
    apply hne
    exact Character.distribution_cornerTestFunction_of_finrank_eq_zero μ (ρ j).representation (hρ j) K hK hz
      ⟨(Hecke.HeckeAlgebra.toTestFunction μ).symm f, hf f (Finset.mem_singleton_self f)⟩

/-- Match a test with nonnegative integral covering traces which detect all the
terms seen by a given test. -/
def IntegralDominatingPairStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c) {ι : Type} (a : ι → p.Term) (x : p.Test),
    ∃ (y : p.Test) (d : ι → ℕ), p.Matches y ∧ (∀ i, p.cover (a i) y = (d i : ℂ)) ∧
      ∀ i, p.cover (a i) x ≠ 0 → d i ≠ 0

set_option maxHeartbeats 2500000 in
theorem integralDominatingPair : IntegralDominatingPairStatement := by
  intro r n _ c p ι a x
  obtain ⟨m,hm,hdisc⟩ := kpWeightedTraceDiscreteness p.hn p.hζ p.K p.H c p.hH p.diagonal p.D p.μZ
  obtain ⟨U,hU,hpair⟩ := (hdisc p.ε p.μ p.ν).1
  have := LocalFieldTopology.generalLinear_nonarchimedean p.F (r+1)
  have : NonarchimedeanGroup p.E := p.D.nonarchimedeanGroup
  obtain ⟨ft,d,hft,hd,hne⟩ := small_unit p.ν (fun i => (a i).L.obj) (fun i => (a i).ha) x.2 hU
  let A := Measure.haarScalarFactor m p.νZ
  have ha : 0 < A ∧ m = A • p.νZ := by
    have : Finite (projection p.G).ker := finite_ker_projection p.G p.hn
    have : SecondCountableTopology p.E := p.D.secondCountableTopology (projection_surjective p.G)
    have hz : IsClosed (Subgroup.center p.E : Set p.E) := by
      rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
    have : LocallyCompactSpace (Subgroup.center p.E) := hz.locallyCompactSpace
    have : SecondCountableTopology (Subgroup.center p.E) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    exact ⟨Measure.haarScalarFactor_pos_of_isHaarMeasure _ _,Measure.isMulLeftInvariant_eq_smul _ _⟩
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast ha.1.ne'
  obtain ⟨f,hf⟩ := hpair ((A : ℂ)⁻¹ • ft) (by
    intro y hy
    exact hft y (fun h => hy (show (A : ℂ)⁻¹ • ft y = 0 by rw [h,smul_zero])))
  refine ⟨(f,ft),d,?_,hd,hne⟩
  intro ω ho ωt hε hω y hy
  have heq : centerAverage p.νZ ωt ft = centerAverage m ωt ((A : ℂ)⁻¹ • ft : SchwartzBruhat p.E) := by
    rw [ha.2]
    calc
      _ = centerAverage p.νZ ωt ((A : ℂ) • ((A : ℂ)⁻¹ • ft) : SchwartzBruhat p.E) := by
        rw [smul_inv_smul₀ hA]
      _ = _ := kpTrace_centerAverage_rescale p.νZ A ωt (↑((A : ℂ)⁻¹ • ft : SchwartzBruhat p.E))
  dsimp only
  rw [heq]
  exact hf ω ho ωt hε hω y hy

end Langlands.KazhdanPatterson.KPTracePlace
