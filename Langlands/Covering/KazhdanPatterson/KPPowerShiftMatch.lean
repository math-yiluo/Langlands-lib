import Langlands.Covering.KazhdanPatterson.KPPowerDifference
import Langlands.Covering.KazhdanPatterson.KPPowerOrbitalDescent
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence

/-! # Normalized orbital matching through the local power shift -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration HarmonicAnalysis UnitConjugation Filter _root_.Topology

variable {F A B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- Matching for a fixed pair of tests with specified identification of stabilizers.
The quotient measures are compared by compatibility with the chosen group Haar measures. -/
def KPOrbitalMatchAt (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F A] [FiniteDimensional F A] [Algebra F B]
    [FiniteDimensional F B] (μA : Measure Aˣ) (μB : Measure Bˣ)
    (g : SchwartzBruhat A) (f : SchwartzBruhat B) (x : B) (y : A)
    (E : conjugationCentralizer x ≃ₜ* conjugationCentralizer y) : Prop :=
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer y))]
    [BorelSpace (LeftQuotient (conjugationCentralizer y))]
    (μH : Measure (conjugationCentralizer y)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (νA : Measure (LeftQuotient (conjugationCentralizer y))),
    IsCompatible _ μA μH νA → ∀ hA : OrbitalIntegralConverges y νA,
    ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer x)))
      (_ : BorelSpace (LeftQuotient (conjugationCentralizer x)))
      (μJ : Measure (conjugationCentralizer x)) (_ : μJ.IsHaarMeasure)
      (_ : μJ.IsMulRightInvariant) (νB : Measure (LeftQuotient (conjugationCentralizer x)))
      (hB : OrbitalIntegralConverges x νB), MeasurePreserving E μJ μH ∧
      IsCompatible _ μB μJ νB ∧ kpLieDelta F x • orbitalDistribution x νB hB f =
        kpLieDelta F y • orbitalDistribution y νA hA g

variable [CharZero F]

omit [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem powerShiftTest (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F A] [FiniteDimensional F A]
    [IsModuleTopology F A] {n : ℕ} (hn : n ≠ 0) (g : SchwartzBruhat A) :
    ∃ f : SchwartzBruhat A, ∀ᶠ X : A in 𝓝 0,
      (∀ γ : Aˣ, f (↑γ⁻¹ * X * ↑γ) = g (↑γ⁻¹ * ((1 + X) ^ n - 1) * ↑γ)) ∧
      ∀ γ : Aˣ, γ ∈ conjugationCentralizer X ↔ γ ∈ conjugationCentralizer ((1 + X) ^ n - 1) := by
  obtain ⟨hc, N, hN, U, hu, ho, h⟩ := powerShift_factor_local F A hn g.hasCompactSupport
  let φ : LocallyConstant A ℂ := ⟨fun x => g ((1 + x) ^ n - 1),
    (SchwartzBruhat.locallyConstant g).comp_continuous hc⟩
  let f : SchwartzBruhat A := ⟨LocallyConstant.indicator φ ho,
    (LocallyConstant.indicator φ ho).isLocallyConstant,
    HasCompactSupport.intro' hu ho.isClosed fun x hx =>
      LocallyConstant.indicator_of_notMem φ ho hx⟩
  refine ⟨f, ?_⟩
  filter_upwards [hN] with X hx
  constructor
  · intro γ
    rw [← units_conj_powerShift]
    by_cases hm : ↑γ⁻¹ * X * ↑γ ∈ U
    · exact LocallyConstant.indicator_of_mem φ ho hm
    · rw [show f _ = 0 from LocallyConstant.indicator_of_notMem φ ho hm]
      exact Eq.symm (not_ne_iff.mp fun he => hm ((h X hx).1 γ (subset_tsupport _ he)))
  · intro γ
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    exact ⟨fun he => (((Commute.one_right _).add_right he).pow_right _).sub_right
      (Commute.one_right _), (h X hx).2 _⟩

variable [IsSemisimpleRing B]

/-- A single test realizes the normalized orbital match at every sufficiently small
regular element, with the identity on the common centralizer. -/
theorem kpPowerShiftMatch (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F B] [FiniteDimensional F B]
    [IsModuleTopology F B] {n : ℕ} (hn : n ≠ 0) (g : SchwartzBruhat B) :
    ∃ f : SchwartzBruhat B, ∀ᶠ X : B in 𝓝 0, X ∈ regularSet F B →
      (1 + X) ^ n - 1 ∈ regularSet F B ∧
      ∃ E : conjugationCentralizer X ≃ₜ* conjugationCentralizer ((1 + X) ^ n - 1),
        (∀ γ, (E γ).val = γ.val) ∧ ∀ μ : Measure Bˣ,
        KPOrbitalMatchAt F μ μ g f X ((1 + X) ^ n - 1) E := by
  obtain ⟨f, hf⟩ := powerShiftTest F hn g
  let c : ℂ := kpPowerShiftScale F B n
  refine ⟨c • f, ?_⟩
  filter_upwards [hf, kpPowerShiftDelta F n (Nat.cast_ne_zero.mpr hn)] with X hx hδ hX
  let Y := (1 + X) ^ n - 1
  let Θ := ContinuousMulEquiv.refl Bˣ
  have hH : ∀ γ, Θ γ ∈ conjugationCentralizer X ↔ γ ∈ conjugationCentralizer Y := hx.2
  let H := conjugationCentralizer Y
  let J := conjugationCentralizer X
  let E := subgroupEquiv Θ hH
  refine ⟨(hδ hX).1, E.symm, fun _ => rfl, fun μ => ?_⟩
  change KPOrbitalMatchAt F μ μ g (c • f) X Y E.symm
  intro _ _ μH _ _ ν hν hconv
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let ν' := ν.map (cosetHomeomorph Θ hH)
  let μJ := μH.map E
  have : μJ.IsHaarMeasure := E.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E μH
  have hpres : MeasurePreserving E.symm μJ μH := by
    have he : Measurable (E : H → J) := E.continuous.measurable
    have he' : Measurable (E.symm : J → H) := E.symm.continuous.measurable
    refine ⟨he', ?_⟩
    change (μH.map E).map E.symm = μH
    rw [Measure.map_map he' he, show (E.symm : J → H) ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id]
  have hcompat : IsCompatible J μ μJ ν' := by
    have hm : μ.map Θ = μ := Measure.map_id
    rw [← hm]
    exact isCompatible_map_cosetHomeomorph Θ hH μ μH ν hν
  have : ν'.Regular := hcompat.regular
  let : T2Space F := LocalFieldTopology.t2Space F
  have hconv' : OrbitalIntegralConverges X ν' := regularOrbitalConvergence (F := F) X hX ν'
  refine ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, ν', hconv', hpres, hcompat, ?_⟩
  have heq : orbitalDistribution X ν' hconv' f = orbitalDistribution Y ν hconv g :=
    integral_orbitalIntegrand_map_cosetHomeomorph Θ hH g f (fun γ => (hx.1 γ).symm) ν
  rw [map_smul, heq, (hδ hX).2, mul_smul, smul_comm]
  rfl

/-- First descend from `A` to `B` and then pull back along the local power shift in `B`.
The smaller group Haar measure works simultaneously for every input test. -/
theorem KPOrbitalDescent.powerShift {i : B →ₐ[F] A} (hi : KPOrbitalDescent i)
    {n : ℕ} (hn : n ≠ 0) (μA : Measure Aˣ) [μA.IsHaarMeasure] :
    ∃ (μB : Measure Bˣ) (_ : μB.IsHaarMeasure), ∀ g : SchwartzBruhat A,
    ∃ f : SchwartzBruhat B, ∀ᶠ X : B in 𝓝 0, i ((1 + X) ^ n - 1) ∈ regularSet F A →
      X ∈ regularSet F B ∧
      ∃ E : conjugationCentralizer X ≃ₜ* conjugationCentralizer (i ((1 + X) ^ n - 1)),
        (∀ γ, (E γ).val = Units.map i.toMonoidHom γ.val) ∧
        KPOrbitalMatchAt F μA μB g f X (i ((1 + X) ^ n - 1)) E := by
  obtain ⟨μB, hμB, T, hT⟩ := hi μA
  refine ⟨μB, hμB, fun g => ?_⟩
  obtain ⟨f, hf⟩ := kpPowerShiftMatch F hn (T g)
  refine ⟨f, ?_⟩
  filter_upwards [hf, kpPowerDifference_det F n (Nat.cast_ne_zero.mpr hn)] with X hx hD hA
  obtain ⟨hy, E, he, hE⟩ := hT _ hA
  have hX : X ∈ regularSet F B := by
    obtain ⟨had, hc⟩ := kpPowerDifference_ad F n X
    rw [mem_regularSet_iff] at hy ⊢
    rw [← (kpFittingDiscriminant _ _ hc hD.1).1, had, hy]
  obtain ⟨-, D, hd, hD'⟩ := hx hX
  refine ⟨hX, D.trans E, fun γ => ?_, ?_⟩
  · change (E (D γ)).val = _
    rw [he, hd]
  unfold KPOrbitalMatchAt
  unfold KPOrbitalDescentAt at hE
  intro mA hmA μH hμH hμH' νA ha hconv
  obtain ⟨mB, hmB, μJ, hμJ, hμJ', νB, hB, hpres, hcomp, h1⟩ := @hE mA hmA μH hμH hμH' νA ha hconv
  obtain ⟨m, hm, μL, hμL, hμL', νC, hC, hpres', hcomp', h2⟩ := @hD' μB mB hmB μJ hμJ hμJ' νB hcomp hB
  exact ⟨m, hm, μL, hμL, hμL', νC, hC, hpres.comp hpres', hcomp', h2.trans (h1 g)⟩

end Langlands.KazhdanPatterson
