import Langlands.Covering.KazhdanPatterson.KPEllipticStarTest
import Langlands.Covering.KazhdanPatterson.KPTraceLocalComparison

/-! # Elliptic pairs for the local trace comparison -/

namespace Langlands.KazhdanPatterson

open BaseChange TraceFormula JacquetLanglands HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ}

theorem kpTrace_elliptic_support [MeasurableSpace (GeneralLinear r F)]
    {f : GeneralLinear r F → ℂ} (hf : IsEllipticSupported f) :
    HasVanishingNonEllipticOrbitalIntegrals f := by
  intro γ _ hγ ν _ _
  have h0 : twistedOrbitFunction (MonoidHom.id (GeneralLinear r F)) γ f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [twistedOrbitFunction_mk, MonoidHom.id_apply, Pi.zero_apply]
      by_contra hx
      exact hγ ((JacquetLanglands.isRegularElliptic_conj_iff x γ).1 (hf _ hx))
  simp only [orbitalIntegral, twistedOrbitalIntegral, h0, Pi.zero_apply, integral_zero]

theorem kpTrace_cover_elliptic_support [MeasurableSpace (GeneralLinear r F)]
    {A : Type} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A)
    {f : σ.Extension → ℂ} (hf : ∀ g, f g ≠ 0 → IsRegularElliptic (projection σ g)) :
    HasVanishingNonEllipticCoverOrbitalIntegrals σ f := by
  intro δ _ hδ _ ν _ _
  have hz (x : σ.Extension) : f (x⁻¹ * δ * x) = 0 := by
    by_contra hx
    have h := hf _ hx
    rw [map_mul, map_mul, map_inv] at h
    exact hδ ((JacquetLanglands.isRegularElliptic_conj_iff _ _).mp h)
  simp only [coverOrbitalIntegral, hz, integral_zero]

open scoped NNReal

/-- Rescale the covering function to preserve its central averages for a change
of Haar measure. -/
theorem kpTrace_centerAverage_rescale {G : Type} [Group G] [MeasurableSpace (Subgroup.center G)]
    (ν : Measure (Subgroup.center G)) (a : ℝ≥0) (ω : Subgroup.center G →* ℂˣ) (f : G → ℂ) :
    centerAverage ν ω ((a : ℂ) • f) = centerAverage (a • ν) ω f := by
  funext g
  simp only [centerAverage, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

universe u

set_option maxHeartbeats 1000000 in
/-- At the second auxiliary place or an ordinary place, prescribed Haar measures
allow comparison pairs of nonzero linear trace for discrete series. -/
def KPEllipticComparisonPairStatement : Prop :=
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
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace τ.Extension := borel _
    letI : BorelSpace τ.Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
      (νZ : Measure (Subgroup.center τ.Extension)) [νZ.IsHaarMeasure]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure],
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
    (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible → IsEssentiallySquareIntegrable π →
    HasScalarCharacter π GeneralLinear.scalar ω →
    ∀ P Q : Prop, ¬ P → ∃ t : KPComparisonPair hn κ H c ε μZ νZ ω P Q,
      Character.distribution μ π hπ t.f ≠ 0 ∧
      ∀ y, t.ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularElliptic (projection τ y)

set_option maxHeartbeats 1000000 in
theorem kpEllipticComparisonPair : KPEllipticComparisonPairStatement.{u} := by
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
  intro _ _ μZ _ νZ _ μ _ ε ω hω W _ _ π hπ hi hs hact P Q hP
  have hZ : IsClosed (Subgroup.center τ.Extension : Set τ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center τ.Extension) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center τ.Extension) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨ν, hν, hpair⟩ := kpEllipticStarTest hr hn hζ κ H c hH hτ D μZ μ
  obtain ⟨f, ft, _, hft, hf, hm, hne⟩ := hpair ε ω hω π hπ hi hs hact
  let a := Measure.haarScalarFactor ν νZ
  have he : ν = a • νZ := Measure.isMulLeftInvariant_eq_smul _ _
  let gt := (a : ℂ) • ft
  have hg (y : τ.Extension) (hy : gt y ≠ 0) :
      y ∈ determinantPowerPreimage τ n ∧ IsRegularElliptic (projection τ y) := by
    apply hft
    intro h
    apply hy
    change (a : ℂ) * ft y = 0
    rw [h, mul_zero]
  refine ⟨⟨f, gt, ?_, fun h => (hP h).elim, fun _ => ⟨kpTrace_elliptic_support hf,
    kpTrace_cover_elliptic_support τ (fun y hy => (hg y hy).2)⟩, fun _ => ⟨?_, ?_⟩⟩, hne, hg⟩
  · intro ωt hε hpow x hx
    have heq : centerAverage νZ ωt gt = centerAverage ν ωt ft := by
      rw [he]
      exact kpTrace_centerAverage_rescale νZ a ωt ft
    rw [heq]
    exact hm ωt hε hpow x hx
  · intro g h
    exact Classical.byContradiction fun h' => h (hf g h').1
  · intro g h
    exact Classical.byContradiction fun h' => h (hg g h').2.1

end Langlands.KazhdanPatterson
