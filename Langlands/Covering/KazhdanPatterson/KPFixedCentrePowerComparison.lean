import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPeriod
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPair
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair
import Langlands.Covering.KazhdanPatterson.KPSmallCentralMatching
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularProduct

/-! # Regular power and small tests with common central measures -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange Hecke
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open scoped _root_.Topology Classical
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" => GeneralLinear r F
local notation "T" => κ.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E

/-- A single choice of measures admits regular power tests away from the
supercuspidal place and small tests away from both auxiliary places. -/
def HasKPPowerComparisonTests [TopologicalSpace E] [MeasurableSpace G] [MeasurableSpace E]
    [MeasurableSpace Fˣ] (μ : Measure Fˣ) (ν : Measure Z) (ω : Fˣ →* ℂˣ) : Prop :=
  (∀ (p q : Prop), ¬p → ∀ u : SchwartzBruhat E, Function.support u ⊆ kpRegularPowerLocus T →
    (q → Function.support u ⊆ kpEllipticPowerLocus T) →
    ∃ b : KPComparisonPair hn κ H c ε μ ν ω p q, b.ft = u ∧
      ∀ x, b.f x = kpStarPullback hn κ H c ε u x) ∧
  ∃ U ∈ 𝓝 (1 : E), ∀ (p q : Prop), ¬p → ¬q → ∀ u : SchwartzBruhat E,
    Function.support u ⊆ U → ∃ b : KPComparisonPair hn κ H c ε μ ν ω p q, b.ft = u

theorem exists_kpPowerComparisonTests [CharZero F] (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (T) (diagonalUnits s,diagonalUnits u) = torusPairing H c s u)
    (D : LocalSplitData (projection T)) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    letI : MeasurableSpace E := borel _
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (μ : Measure Fˣ) [μ.IsHaarMeasure],
      ∃ ν : Measure Z, ν.IsHaarMeasure ∧ ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
        (ω : Fˣ →* ℂˣ), IsOpen (ω.ker : Set Fˣ) → HasKPPowerComparisonTests hn κ H c ε μ ν ω := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology T D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ μ hμ
  obtain ⟨ν,hν,hreg⟩ := kpRegularStarPullbackTest hr hn hζ κ H c hH hdiag D μ
  obtain ⟨τ,hτ,U,hU,hsmall⟩ := kpSmallCentralMatching hr hn hζ κ H c hH hdiag D μ
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let a := Measure.haarScalarFactor τ ν
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure τ ν).ne'
  have he : τ = a • ν := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨ν,hν,?_⟩
  intro ε ω hω
  constructor
  · intro p q hp u hu hell
    obtain ⟨f,hf,hm⟩ := hreg ε u (by
      intro y hy
      obtain ⟨h,x,hx⟩ := hu hy
      refine ⟨?_,h⟩
      change projection T y ∈ determinantPowerSubgroup n r F
      rw [hx,mem_determinantPowerSubgroup,map_pow]
      exact ⟨_,rfl⟩)
    have hfel (hq : q) : IsEllipticSupported f := by
      intro z hz
      apply kpTrace_elliptic_of_power (n := n)
      by_contra h
      apply hz
      rw [hf,kpStarPullback,Finset.sum_eq_zero,mul_zero,zero_div]
      intro t _
      suffices u (inl T t * kpTwistedStarMap hn κ H c z) = 0 from mul_eq_zero_of_left this _
      by_contra ht
      apply h
      simpa only [map_mul,projection_inl,one_mul,projection_kpTwistedStarMap] using (hell hq ht).1
    refine ⟨⟨f,u,hm ω hω,fun h => (hp h).elim,?_,?_⟩,rfl,hf⟩
    · intro h
      have hq := h.resolve_left hp
      exact ⟨kpTrace_elliptic_support (hfel hq),kpTrace_cover_elliptic_support T
        (fun _ hy => (hell hq hy).1)⟩
    · intro hq
      exact ⟨fun g h => Classical.byContradiction fun h' => h (hfel hq g h').1,
        fun g h => Classical.byContradiction fun h' => h (hu h').1⟩
  · let K := determinantPowerPreimageOpenSubgroup n T hn D
    refine ⟨_,Filter.inter_mem (D.continuous_projection.continuousAt.preimage_mem_nhds
      (by simpa using hU : U ∈ 𝓝 (projection T 1))) (K.isOpen.mem_nhds K.one_mem),?_⟩
    intro p q hp hq u hu
    let v := (a : ℂ)⁻¹ • u
    have hv (y) (hy : v y ≠ 0) : u y ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨f,_,hm⟩ := hsmall ε v (fun y hy => (hu (hv y hy)).1) (fun y hy => (hu (hv y hy)).2)
    refine ⟨⟨f,u,?_,fun h => (hp h).elim,fun h => (h.elim hp hq).elim,fun h => (hq h).elim⟩,rfl⟩
    intro η hε hη x hx
    have heq : centerAverage τ η v = centerAverage ν η u := by
      rw [he, ← kpTrace_centerAverage_rescale]
      exact congrArg (fun w : SchwartzBruhat E => centerAverage ν η w) (smul_inv_smul₀ ha u)
    rw [← heq]
    exact hm ω hω η hε hη x hx

namespace HasKPPowerComparisonTests
variable [TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [IsTopologicalGroup (κ.pointwiseMul (determinantTwist H c)).Extension]
  [T2Space (κ.pointwiseMul (determinantTwist H c)).Extension]
  [LocallyCompactSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [TotallyDisconnectedSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [MeasurableSpace (GeneralLinear r F)] [MeasurableSpace Fˣ]
  [MeasurableSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [BorelSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  {μ : Measure Fˣ} {ν : Measure (Subgroup.center (κ.pointwiseMul (determinantTwist H c)).Extension)}
  {ω : Fˣ →* ℂˣ} (h : HasKPPowerComparisonTests hn κ H c ε μ ν ω)
  (ν₀ : Measure (κ.pointwiseMul (determinantTwist H c)).Extension) [ν₀.IsHaarMeasure]
include h
omit [NeZero n]

/-- At an unrestricted place one comparison pair has integral covered traces
and detects every representation detected by any of a given finite list of tests. -/
theorem dominating {p q : Prop} (hp : ¬p) (hq : ¬q) (s : Finset (SchwartzBruhat E)) :
    ∃ b : KPComparisonPair hn κ H c ε μ ν ω p q,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V) (ha : IsAdmissible ρ),
      ∃ m : ℕ, Character.distribution ν₀ ρ ha b.ft = (m : ℂ) ∧
        ∀ f ∈ s, Character.distribution ν₀ ρ ha f ≠ 0 → m ≠ 0 := by
  obtain ⟨U,hU,hpair⟩ := h.2
  obtain ⟨L,_,hL⟩ := TraceFormula.RestrictedTensor.exists_compact_openSubgroup_subset hU
  obtain ⟨K,hKL,hK,hs⟩ := TestFunction.commonCompactOpenBiInvariance E s L
  let a := (ν₀.real (K : Set E) : ℂ)
  let u := a⁻¹ • TestFunction.subgroupIndicator K hK
  have hu : Function.support u ⊆ U := by
    intro x hx
    apply hL
    apply hKL
    by_contra h'
    exact hx (show a⁻¹ * TestFunction.subgroupIndicator K hK x = 0 by
      rw [show TestFunction.subgroupIndicator K hK x = 0 from Set.indicator_of_notMem h' _,mul_zero])
  obtain ⟨b,hb⟩ := hpair p q hp hq u hu
  refine ⟨b,?_⟩
  intro V _ _ ρ ha
  refine ⟨Module.finrank ℂ (fixedVectors ρ K.toSubgroup),?_,?_⟩
  · rw [hb,show u = a⁻¹ • TestFunction.subgroupIndicator K hK by rfl,map_smul,smul_eq_mul,
      Character.distribution_subgroupIndicator ν₀ ρ ha K hK]
    exact inv_mul_cancel_left₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero ν₀ K hK) _
  · intro f hf hne hz
    apply hne
    exact Character.distribution_cornerTestFunction_of_finrank_eq_zero ν₀ ρ ha K hK hz
      ⟨(HeckeAlgebra.toTestFunction ν₀).symm f,hs f hf⟩

/-- At the second auxiliary place, summability for comparison pairs gives
finite support on each periodic test for weights with a gap at zero. -/
theorem finite {p q : Prop} (hp : ¬p) {K : OpenSubgroup E} (hK : IsCompact (K : Set E))
    {g : E} {z : Z} {m : ℕ} (hper : IsKPEllipticPeriod T K g z m)
    {I : Type*} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ E (V i)) (ha : ∀ i, IsAdmissible (π i))
    (Ω : Z →* ℂˣ) (hz : ∀ i (w : Z) x, π i w.val x = (Ω w : ℂ) • x)
    {t : I → ℂ} {b : ℝ} (hb : 0 < b) (ht : ∀ i, t i ≠ 0 → b ≤ ‖t i‖)
    (hs : ∀ a : KPComparisonPair hn κ H c ε μ ν ω p q,
      Summable (fun i => t i * Character.distribution ν₀ (π i) (ha i) a.ft)) :
    {i | t i ≠ 0 ∧ Character.distribution ν₀ (π i) (ha i)
      (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ≠ 0}.Finite := by
  refine IsKPEllipticPeriod.finite T ν₀ hK hper π ha Ω hz hb ht ?_
  intro f hf
  obtain ⟨a,he,_⟩ := h.1 p q hp f (fun _ h' => ⟨(hf h').1.1,(hf h').2⟩) (fun _ => hf)
  rw [← he]
  exact hs a

end HasKPPowerComparisonTests
end Langlands.KazhdanPatterson
