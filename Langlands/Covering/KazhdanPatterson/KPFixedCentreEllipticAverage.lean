import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticOrbital
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest

/-! # Orbital matching via elliptic character averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Average
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
  [MeasurableSpace (E ⧸ Subgroup.center E)]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Where `P` holds, the conjugation average gives a fixed multiple of
the conjugate character whenever the latter has a value. -/
def HasKPEllipticCharacterAverage (P : E → Prop) (μ : Measure (E ⧸ Subgroup.center E))
    (π : Representation ℂ E V) (hπ : IsAdmissible π) (s : ℂ) (f : E → ℂ) : Prop :=
  ∀ x, P x → ∀ a : ℂ, HasCharacterValue π hπ x a →
    (∫ q, f (centralConj x q) ∂μ) = s * star a

theorem HasKPEllipticCharacterAverage.smul {P : E → Prop} {μ : Measure (E ⧸ Subgroup.center E)}
    {π : Representation ℂ E V} {hπ : IsAdmissible π} {s : ℂ} {f : E → ℂ}
    (h : HasKPEllipticCharacterAverage P μ π hπ s f) (b : ℂ) :
    HasKPEllipticCharacterAverage P μ π hπ (b * s) (b • f) := by
  intro x hx a ha
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h x hx a ha, mul_assoc]

end Average

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear r F) W} {ω : Fˣ →* ℂˣ}
local notation "G" => GeneralLinear r F
local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (σ)
local notation "Q" => E ⧸ Subgroup.center E
local notation "P" => G ⧸ Subgroup.center G
local notation "sLift" => kpTwistedStarMap hn K H c

/-- If the two averages give the conjugate characters with compatible
scalings and both tests have vanishing nonelliptic orbital integrals,
the tests match at every regular power. -/
theorem IsKPCharacterLift.orbital_of_averages (h : IsKPCharacterLift hn K H c D ε ρ π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin r → Fˣ, (σ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    {f : G → ℂ} {u : E → ℂ} (hf : Continuous f) (hu : @Continuous _ _ D.topology _ u)
    (hnf : HasVanishingNonEllipticOrbitalIntegrals f)
    (hnu : HasVanishingNonEllipticCoverOrbitalIntegrals σ u) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace P] [BorelSpace P] [MeasurableSpace Q] [BorelSpace Q]
      (μ : Measure Q) [μ.IsHaarMeasure] (hρ : IsAdmissible ρ) (hπ : IsAdmissible π)
      (s t : ℂ), s = t * (kpCharacterLiftConstant F r n c : ℂ)⁻¹ * n →
    HasKPEllipticCharacterAverage IsRegularElliptic (μ.map (kpCentralQuotientProjection σ)) π hπ s f →
    HasKPEllipticCharacterAverage (fun y => IsRegularElliptic (projection σ y)) μ ρ hρ t u →
    ∀ x : G, IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ f u x (sLift x) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ _ _ μ hμ hρ hπ s t hst hlin hcov x hx
  have hreg := kpRegular_of_regular_pow hx
  by_cases hel : IsRegularElliptic x
  · have he := kpTrace_elliptic_power hel hx
    obtain ⟨a,b,ha,hb,_⟩ := h.2.2.2.choose_spec.choose_spec x hx
    have hv := h.elliptic_of_star hζ hr hω htr he
      (kpStar_scalar_root hζ hn (fun z => Subtype.ext z.property) K H c hH hdiag x hx) ha (hb x rfl)
    have hall : ∀ g ∈ glCentralizer x, Commute (sectionMap σ g) (sLift x) := by
      intro g hg
      apply commute_kpTwistedStarMap_of_commute_projection
      rw [projection_sectionMap]
      rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hg
    apply HasKPCentralConjComparison.to_identity σ D hr hn hel hall hf hu μ
    have hval := congrArg (starRingEnd ℂ) hv
    have hrstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal _
    simp only [map_mul, map_inv₀, map_natCast] at hval
    simp only [starRingEnd_apply, hrstar] at hval
    unfold HasKPCentralConjComparison
    rw [hlin x hel _ (hb x rfl), hcov (sLift x) (by simpa only [projection_kpTwistedStarMap] using he) a ha,
      mul_left_comm (kpWeylDiscriminantFactor (x ^ n) : ℂ), hval, hst]
    ring
  · have hne : ¬ IsRegularElliptic (x ^ n) := fun h' => hel
      (kpTrace_elliptic_of_commute h' hreg ((Commute.refl x).pow_left n))
    intro ν hν hi
    have hzero := hnu.center_mul_star hn K H c hx 1 (by
      simp only [Subgroup.coe_one, one_mul, projection_kpTwistedStarMap]
      exact hne) ν hν hi
    simp only [Subgroup.coe_one, one_mul] at hzero
    rw [hzero, hnf x hreg hel ν hν hi, mul_zero, mul_zero]

end Langlands.KazhdanPatterson
