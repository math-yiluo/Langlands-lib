import Langlands.Covering.KazhdanPatterson.KPRegularStarSupport
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair
import Langlands.Covering.KazhdanPatterson.KPTraceScalarRestriction
import Langlands.Covering.KazhdanPatterson.KPCoverRegularValues

/-! # A common elliptic character witness for a summable trace comparison -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)
open Hecke.TestFunction (characteristic)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 1500000 in
/-- Some term in the summable comparison has the prescribed scalar-power action
and a nonzero character on the star of an elliptic element where the linear
character is also nonzero. -/
def KPTraceEllipticWitnessStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)],
    0 < r → ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space F
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace τ.Extension := borel _
    letI : BorelSpace τ.Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
      (νZ : Measure (Subgroup.center τ.Extension)) [νZ.IsHaarMeasure]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
    (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible → IsEssentiallySquareIntegrable π →
    HasScalarCharacter π GeneralLinear.scalar ω →
    (∀ z, ‖(ω z : ℂ)‖ = 1) →
    ∀ {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ τ.Extension (V i)) (hρ : ∀ i, IsAdmissible (ρ i)) (m : ι → ℂ),
    (∀ i, (ρ i).IsIrreducible ∧ IsUnitarizable (ρ i) ∧
      ∀ a z, ρ i (inl τ a) z = (ε.val a : ℂ) • z) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
      AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft →
      Summable (fun i => m i * Character.distribution ν (ρ i) (hρ i) ft) ∧
      Character.distribution μ π hπ f = ∑' i, m i * Character.distribution ν (ρ i) (hρ i) ft) →
    ∃ i, m i ≠ 0 ∧ (∀ z v, ρ i (scalarPowerLift τ n z) v = (ω z : ℂ) • v) ∧
      ∃ (y : GeneralLinear r F) (a d : ℂ), IsRegularElliptic y ∧ IsRegularElliptic (y ^ n) ∧
        a ≠ 0 ∧ HasCharacterValue π hπ y a ∧ d ≠ 0 ∧
        HasCharacterValue (ρ i) (hρ i) (kpTwistedStarMap hn κ H c y) d

set_option maxHeartbeats 1500000 in
theorem kpTraceEllipticWitness : KPTraceEllipticWitnessStatement.{u} := by
  classical
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH τ hτ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology τ D
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace τ.Extension := borel _
  have : BorelSpace τ.Extension := ⟨rfl⟩
  intro _ _ μZ _ νZ _ μ _ ν _ ε ω hω W _ _ π hπ hi hs hact hu ι V _ _ ρ hρ m hrep htr
  have := generalLinear_isMulRightInvariant F r μ
  obtain ⟨s, hpow, htrace⟩ := kpTraceScalarRestriction hn κ H c ε ν μZ νZ ω hu
    (Character.distribution μ π hπ) ρ hρ m (fun i => ⟨(hrep i).1, (hrep i).2.1⟩) htr
  have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hi
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) π.asModule
  have hopen := hact.isOpen_ker GeneralLinear.scalarContinuous.continuous hπ.1
  obtain ⟨x, b, _, hx, hb, hne⟩ := kpEllipticStarNonvanishing hr hn hζ κ H c hH hτ ε ω hω π hπ hi hs hact
  have hb0 : b x ≠ 0 := by
    intro hzero
    apply hne
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    by_cases ht : t ^ n = x ^ n
    case neg => simp [ht]
    have he : b t = 0 := by
      obtain ⟨z, rfl⟩ := (kp_elliptic_pow_eq_iff hζ hx t).mp ht
      have h := (hb _ ht).unique (hasCharacterValue_mul_left_of_scalar (hb x rfl) (hact z.val))
      simpa only [hzero, mul_zero] using h
    simp [he]
  obtain ⟨U, hU, hUx, hval⟩ := hb x rfl μ
  let B := U ∩ (fun z : GeneralLinear r F => z ^ n) ⁻¹' {y | IsRegularElliptic y}
  have hB : B ∈ 𝓝 x := (hU.inter ((isOpen_regularElliptic F r).preimage
    (continuous_id'.pow n))).mem_nhds ⟨hUx, hx⟩
  obtain ⟨J, hJ, hJc, _, hsub, htest⟩ := kpRegularStarSupport hn κ H c ε D μ
    (Character.distribution μ π hπ) b x hx.1 (fun t ht => hb t ht μ) hne B hB
  let ft := characteristic hJ hJc
  have hft (y : τ.Extension) (hy : ft y ≠ 0) :
      y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y) := by
    obtain ⟨z, hz, rfl⟩ := hsub ((Hecke.TestFunction.support_characteristic hJ hJc).subset hy)
    have hp : projection τ (kpTwistedStarMap hn κ H c z) = z ^ n := projection_kpTwistedStarMap hn κ H c z
    change projection τ _ ∈ determinantPowerSubgroup n r F ∧ _
    rw [hp, mem_determinantPowerSubgroup, map_pow]
    exact ⟨⟨_, rfl⟩, hz.2.1⟩
  have hZ : IsClosed (Subgroup.center τ.Extension : Set τ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center τ.Extension) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center τ.Extension) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨η, hη, hpair⟩ := kpRegularStarPullbackTest hr hn hζ κ H c hH hτ D μZ
  obtain ⟨f, hf, hm⟩ := hpair ε ft hft
  let a := Measure.haarScalarFactor η νZ
  have he : η = a • νZ := Measure.isMulLeftInvariant_eq_smul _ _
  let gt := (a : ℂ) • ft
  have hmatch : AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f gt := by
    intro ωt hε hωt y hy
    have heq : centerAverage νZ ωt gt = centerAverage η ωt ft := by
      rw [he]
      exact kpTrace_centerAverage_rescale νZ a ωt ft
    rw [heq]
    exact hm ω hopen ωt hε hωt y hy
  have hlin := htest f hf
  rw [(htrace f gt hmatch).2] at hlin
  by_contra hnex
  apply hlin
  refine (tsum_congr ?_).trans (tsum_zero)
  intro i
  by_cases hm0 : m i.val = 0
  · rw [hm0, zero_mul]
  apply mul_eq_zero_of_right
  rw [show gt = (a : ℂ) • ft from rfl, map_smul]
  suffices Character.distribution ν (ρ i.val) (hρ i.val) ft = 0 by rw [this, smul_zero]
  refine eq_of_hasLocalValue_of_support ν _ 0 ft fun g hg => ?_
  obtain ⟨d, hd⟩ := coverRegularValues τ D hn (fun z => Subtype.ext z.property)
    (ρ i.val) (hρ i.val) (hrep i.val).1 g (hft g hg).2
  have hd0 : d = 0 := by
    by_contra hd0
    obtain ⟨y, hy, rfl⟩ := hsub ((Hecke.TestFunction.support_characteristic hJ hJc).subset hg)
    have hy' : IsRegularElliptic (y ^ n) := hy.2
    have hy0 := kpTrace_elliptic_of_power y hy'
    obtain ⟨e, he'⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi y hy0.1
    have heq : e = b x := (he' μ).unique ⟨U, hU, hy.1, hval⟩
    exact hnex ⟨i.val, hm0, hpow i.val i.property, y, e, d, hy0, hy', heq ▸ hb0, he', hd0, hd⟩
  refine ⟨d, hd ν, Set.univ, isOpen_univ, Set.mem_univ _, fun g _ => ?_⟩
  rw [hd0, zero_mul]
  rfl

end Langlands.KazhdanPatterson
