import Langlands.Covering.KazhdanPatterson.KPRegularStarLocalValue
import Langlands.Covering.KazhdanPatterson.KPLocalSheetMeasure
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular

/-! # The lift identity from a normalized comparison on regular tests -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

private theorem character_of_local {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (x : G) (a : ℂ) :
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (ν : Measure G) [ν.IsHaarMeasure], HasLocalValue ν (Character.distribution ν π hπ) x a →
      HasCharacterValue π hπ x a := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro ν _ h μ _
  obtain ⟨U, hu, hx, hU⟩ := h
  refine ⟨U, hu, hx, ?_⟩
  intro f hf
  let c := Measure.haarScalarFactor μ ν
  have he : μ = c • ν := Measure.isMulLeftInvariant_eq_smul _ _
  have he' : Character.distribution μ π hπ f = (c : ℂ) * Character.distribution ν π hπ f := by
    exact (show ∀ (η : Measure G) [IsFiniteMeasureOnCompacts η] [η.IsMulLeftInvariant], η = c • ν →
        Character.distribution η π hπ f = (c : ℂ) * Character.distribution ν π hπ f from by
      intro η _ _ hη
      subst η
      exact BaseChange.distribution_smul_measure ν π hπ c f) μ he
  rw [he', hU f hf, he, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  ring

universe u v

set_option maxHeartbeats 1000000 in
/-- For suitably normalized measures a scalar trace comparison on matching
pairs with regular determinant-power support upstairs implies the character
lift relation. -/
def KPCharacterLiftOfTraceStatement : Prop :=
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
    ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (πt : Representation ℂ τ.Extension V) (π : Representation ℂ (GeneralLinear r F) W)
      (hπt : IsAdmissible πt) (hπ : IsAdmissible π),
    πt.IsIrreducible → (∀ (a : rootsOfUnity n F) (w : V), πt (inl τ a) w = (ε.val a : ℂ) • w) →
    π.IsIrreducible →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
      AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft →
      Character.distribution ν πt hπt ft =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ f) →
    IsKPCharacterLift hn κ H c D ε πt π

set_option maxHeartbeats 1000000 in
theorem kpCharacterLiftOfTrace : KPCharacterLiftOfTraceStatement.{u,v} := by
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
  intro ε ω hω V W _ _ _ _ πt π hπt hπ hit hg hi htr
  refine ⟨hit, hg, hi, hπt, hπ, ?_⟩
  intro x hx
  have hb (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : ∃ b, HasCharacterValue π hπ t b :=
    BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ hi t
      (kpRegular_of_regular_pow (show IsRegularSemisimple (t ^ n) by rw [ht]; exact hx))
  choose! b hb using hb
  let C := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)
  have hv := kpRegularStarLocalValue hn κ H c ε D μ ν (Character.distribution μ π hπ)
    (Character.distribution ν πt hπt) C b x hx (fun t ht => hb t ht μ) (hvol _) (by
      intro ft hft
      obtain ⟨f, hf, hm⟩ := hpair ε ft hft
      exact ⟨f, hf, htr f ft hft (hm ω hω)⟩)
  refine ⟨_, b, character_of_local πt hπt _ _ ν hv, hb, ?_⟩
  have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
  have hd := (kpWeylFactor_regular hx).1
  unfold C
  field_simp

end Langlands.KazhdanPatterson
