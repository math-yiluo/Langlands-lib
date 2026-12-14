import Langlands.Covering.KazhdanPatterson.KPCharacterLiftOfTrace
import Langlands.Covering.KazhdanPatterson.KPCoverRegularValues
import Langlands.JacquetLanglands.DivisionTraceIndependence

/-! # Character comparison for finite weighted sums of traces -/

namespace Langlands.KazhdanPatterson

open JacquetLanglands HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u v

set_option maxHeartbeats 1000000 in
/-- A finite weighted comparison on regular matching tests yields the
pointwise identity with the original scalar and the degree Jacobian. -/
def KPFiniteTraceCharacterStatement : Prop :=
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
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center τ.Extension)]
      [BorelSpace (Subgroup.center τ.Extension)] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
      (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure (GeneralLinear r F)) (νZ : Measure (Subgroup.center τ.Extension))
      (_ : μ.IsHaarMeasure), νZ.IsHaarMeasure ∧
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
      IsOpen (ω.ker : Set Fˣ) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible →
    ∀ {ι : Type} {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ τ.Extension (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
      (s : Finset ι) (m : ι → ℂ) (C : ℂ), (∀ i ∈ s, (ρ i).IsIrreducible) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
      AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft →
      ∑ i ∈ s, m i * Character.distribution ν (ρ i) (hρ i) ft = C * Character.distribution μ π hπ f) →
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
    ∃ (a : ι → ℂ) (b : GeneralLinear r F → ℂ),
      (∀ i ∈ s, HasCharacterValue (ρ i) (hρ i) (kpTwistedStarMap hn κ H c x) (a i)) ∧
      (∀ t, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) ∧
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
        (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * (∑ i ∈ s, m i * a i) =
        C * ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
          (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)

set_option maxHeartbeats 1000000 in
theorem kpFiniteTraceCharacter : KPFiniteTraceCharacterStatement.{u,v} := by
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
  intro _ _ _ _ μZ _ ν _
  obtain ⟨μ, hμ, hvol⟩ := kpLocalSheetMeasure D ν
  have := BaseChange.generalLinear_isMulRightInvariant F r μ
  obtain ⟨νZ, hνZ, hpair⟩ := kpRegularStarPullbackTest hr hn hζ κ H c hH hτ D μZ
  refine ⟨μ, νZ, hμ, hνZ, ?_⟩
  intro ε ω hω W _ _ π hπ hi ι V _ _ ρ hρ s m C hirr htr x hx
  have hb (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : ∃ b, HasCharacterValue π hπ t b :=
    BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi t
      (kpRegular_of_regular_pow (show IsRegularSemisimple (t ^ n) by rw [ht]; exact hx))
  choose! b hb using hb
  have ha (i : ι) (h : i ∈ s) : ∃ a, HasCharacterValue (ρ i) (hρ i) (kpTwistedStarMap hn κ H c x) a := by
    apply coverRegularValues τ D hn (fun z => Subtype.ext z.property) (ρ i) (hρ i) (hirr i h)
    rwa [show projection τ (kpTwistedStarMap hn κ H c x) = x ^ n from projection_kpTwistedStarMap hn κ H c x]
  choose! a ha using ha
  let Θ (i : ι) := Character.distribution ν (ρ i) (hρ i)
  have hv := kpRegularStarLocalValue hn κ H c ε D μ ν (Character.distribution μ π hπ)
    (∑ i ∈ s, m i • Θ i) C b x hx (fun t ht => hb t ht μ) (hvol _) (by
      intro ft hft
      obtain ⟨f, hf, hm⟩ := hpair ε ft hft
      refine ⟨f, hf, ?_⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact htr f ft hft (hm ω hω))
  have hv' := hasLocalValue_sum s ν Θ m a (kpTwistedStarMap hn κ H c x) (fun i h => ha i h ν)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hv'.unique hv]
  have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
  have hd := (kpWeylFactor_regular hx).1
  field_simp

end Langlands.KazhdanPatterson
