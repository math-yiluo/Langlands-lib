import Langlands.Covering.KazhdanPatterson.KPRegularStarDual
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftOfTrace
import Langlands.Covering.KazhdanPatterson.KPLiftPowerTest
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Simultaneous trace transfer on regular covering tests -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory JacquetLanglands Set
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "G" => CentralTwoCocycle.pointwiseMul K (determinantTwist H c)

/-- Normalization of the star pullback for Haar measures agreeing on local sheets. -/
def kpRegularLiftTraceScale (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) (c : ℤ) : ℂ :=
  (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)

include hH hr hψ

/-- One scalar normalizes the star pullback for every regular test and every
lift pair, for given Haar measures. -/
theorem kpRegularLiftTrace [Fintype (rootsOfUnity n F)] (hr' : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (η : Measure (GeneralLinear r F)) [η.IsHaarMeasure],
    ∃ z : ℂ, ∀ ft : SchwartzBruhat σ.Extension,
      (∀ g, ft g ≠ 0 → IsRegularSemisimple (projection σ g)) →
      ∃ f : SchwartzBruhat (GeneralLinear r F), (∀ x, f x = z * kpStarPullback hn κ H c ε ft x) ∧
      ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        {τ : Representation ℂ σ.Extension V} {π : Representation ℂ (GeneralLinear r F) W},
        IsKPCharacterLift hn κ H c D ε τ π → ∀ (ht : IsAdmissible τ) (hπ : IsAdmissible π),
        Character.distribution ν τ ht ft = Character.distribution η π hπ f := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro ν _ η _
  obtain ⟨μ, hμ, hvol⟩ := kpLocalSheetMeasure D ν
  have := BaseChange.generalLinear_isMulRightInvariant F r μ
  let C := kpRegularLiftTraceScale F r n c
  let s := Measure.haarScalarFactor μ η
  have hm : μ = s • η := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨C * (s : ℂ), ?_⟩
  intro ft hft
  let f : SchwartzBruhat (GeneralLinear r F) := ⟨_, kpStarPullback_mem hn κ H c D ε ft hft
    (kpRegularStarContinuity hn κ H c D)⟩
  refine ⟨(C * (s : ℂ)) • f, fun _ => rfl, ?_⟩
  intro V W _ _ _ _ τ π h ht hπ
  let T := Character.distribution μ π hπ
  let A := C • kpRegularStarDual hn κ H c ε T
  have hscale : T f = (s : ℂ) * Character.distribution η π hπ f := by
    unfold T
    rw [← BaseChange.distribution_smul_measure η π hπ s f]
    congr 2
  suffices hh : Character.distribution ν τ ht ft = A ft by
    unfold A at hh
    rw [LinearMap.smul_apply, kpRegularStarDual_apply hn κ H c ε T ft f (fun _ => rfl),
      hscale, smul_eq_mul, ← mul_assoc] at hh
    rw [hh, map_smul, smul_eq_mul]
  apply eq_of_hasLocalValue_of_support ν
  intro g hg
  have hreg := hft g hg
  by_cases hp : ∃ x : GeneralLinear r F, projection σ g = x ^ n
  · obtain ⟨x, hx⟩ := hp
    have hxreg : IsRegularSemisimple (x ^ n) := hx ▸ hreg
    obtain ⟨_, _, hrel⟩ := h.2.2.2
    obtain ⟨u, b, hu, hb, he⟩ := hrel x hxreg
    have hv := kpRegularStarLocalValue hn κ H c ε D μ ν T A C b x hxreg
      (fun t ht => hb t ht μ) (hvol _) (by
        intro k hk
        let l : SchwartzBruhat (GeneralLinear r F) := ⟨_, kpStarPullback_mem hn κ H c D ε k
          (fun y hy => (hk y hy).2) (kpRegularStarContinuity hn κ H c D)⟩
        refine ⟨l, fun _ => rfl, ?_⟩
        unfold A
        rw [LinearMap.smul_apply, kpRegularStarDual_apply hn κ H c ε T k l (fun _ => rfl),
          smul_eq_mul])
    have hu' : HasLocalValue ν A (kpTwistedStarMap hn κ H c x) u := by
      refine Eq.mp (congrArg (HasLocalValue ν A (kpTwistedStarMap hn κ H c x)) ?_) hv
      have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
      have hd := (kpWeylFactor_regular hxreg).1
      unfold C kpRegularLiftTraceScale
      field_simp
      rw [div_eq_inv_mul]
      exact he.symm
    have hk : g * (kpTwistedStarMap hn κ H c x)⁻¹ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
    obtain ⟨a, ha⟩ := hk
    have hs : inl σ a * kpTwistedStarMap hn κ H c x = g := by rw [ha, inv_mul_cancel_right]
    rw [← hs]
    refine ⟨(ε.val a : ℂ) * u, BaseChange.hasCharacterValue_mul_left_of_scalar hu (h.2.1 a) ν,
      kpLocalValue_mul_left hu' ?_⟩
    intro k
    unfold A
    rw [LinearMap.smul_apply, LinearMap.smul_apply, kpRegularStarDual_translate,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  · have hnot : ¬ IsGoodCoverElement (projection σ) g := by
      intro hgood
      have hmem : g ∈ kpGoodRegularNonpowers σ := ⟨hreg, hgood, hp⟩
      rw [kpGoodRegularNonpowers_eq_empty hζ hH hr hψ kpGoodRegularSupport hr' h1] at hmem
      exact hmem
    obtain ⟨Θ, _, val, _⟩ := kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ D V τ ht h.1
    have he := hasCharacterValue_eq_zero_of_not_good ε h.2.1 (val g hreg) hnot
    refine ⟨0, he ▸ val g hreg ν, kpRegularStarDual_nonpower hn κ H c ε D μ ν T C g hreg ?_⟩
    exact fun x hx => hp ⟨x, hx.symm⟩

end Langlands.KazhdanPatterson
