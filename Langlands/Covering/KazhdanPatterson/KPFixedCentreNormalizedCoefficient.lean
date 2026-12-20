import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticAverage
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverOrbits
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePseudoTests
import Langlands.Covering.KazhdanPatterson.KPCoefficientDecay
import Langlands.Covering.KazhdanPatterson.KPEllipticTestCoefficient
import Langlands.Covering.KazhdanPatterson.KPRadicalIntegrability
import Langlands.BaseChange.EllipticOrbitalCoefficientProof
import Langlands.BaseChange.SquareIntegrableCoefficientConstantTerm
import Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing

/-! # Normalized coefficients for the local orbital comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open _root_.Topology MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

section Coefficient
variable {E : Type} [Group E] [TopologicalSpace E] [MeasurableSpace (E ⧸ Subgroup.center E)]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A conjugate coefficient scaled by the formal degree on the full central
quotient and evaluated on a vector and smooth dual vector pairing to one. -/
def IsKPNormalizedCoefficient (μ : Measure (E ⧸ Subgroup.center E))
    (π : Representation ℂ E V) (f : E → ℂ) : Prop :=
  ∃ (d : ℝ) (v : V) (ℓ : SmoothDual π), IsCentralFormalDegree μ π d ∧
    ℓ.val v = 1 ∧ f = ellipticTestCoefficient π d v ℓ

variable [IsTopologicalGroup E] {μ : Measure (E ⧸ Subgroup.center E)}
  {π : Representation ℂ E V} {f : E → ℂ}

theorem IsKPNormalizedCoefficient.continuous (hf : IsKPNormalizedCoefficient μ π f)
    (hπ : IsAdmissible π) : Continuous f := by
  obtain ⟨d,v,ℓ,_,_,rfl⟩ := hf
  exact continuous_ellipticTestCoefficient π d v ℓ hπ

omit [IsTopologicalGroup E] in
theorem IsKPNormalizedCoefficient.anti (hf : IsKPNormalizedCoefficient μ π f)
    (z : E) (a : ℂˣ) (ha : ‖(a : ℂ)‖ = 1) (hz : ∀ w, π z w = (a : ℂ) • w) (g : E) :
    f (z * g) = (a⁻¹ : ℂˣ) * f g := by
  obtain ⟨d,v,ℓ,_,_,rfl⟩ := hf
  exact ellipticTestCoefficient_anti π d v ℓ z a ha hz g

end Coefficient

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "G" => GeneralLinear r F
local notation "P" => G ⧸ Subgroup.center G

section Ordinary
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  centralQuotientMeasurableSpace centralQuotientBorelSpace

variable {π : Representation ℂ (GeneralLinear r F) V}
  {μ : Measure (GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F))} [μ.IsHaarMeasure]
  {f : GeneralLinear r F → ℂ}

omit [CharZero F] in
theorem exists_kpNormalizedCoefficient (μ : Measure P) [μ.IsHaarMeasure]
    (hπ : IsSquareIntegrable π) (hi : π.IsIrreducible) :
    ∃ f, IsKPNormalizedCoefficient μ π f := by
  obtain ⟨d, hd⟩ := exists_isCentralFormalDegree F r μ π hπ hi
  obtain ⟨v, ℓ, hv⟩ := exists_normalized_ellipticTestCoefficient_pair π hπ.isAdmissible hi
  exact ⟨_, d, v, ℓ, hd, hv, rfl⟩

theorem IsKPNormalizedCoefficient.average (hf : IsKPNormalizedCoefficient μ π f)
    (hr : 0 < r) (hπ : IsSquareIntegrable π) (hi : π.IsIrreducible) :
    HasKPEllipticCharacterAverage IsRegularElliptic μ π hπ.isAdmissible 1 f := by
  obtain ⟨d,v,ℓ,hd,hv,rfl⟩ := hf
  intro x hx a ha
  obtain ⟨o,ho,_,hint⟩ := ellipticOrbitalCoefficient F r hr μ π hπ hi d hd x hx a ha v ℓ
  have he : (fun q => ellipticTestCoefficient π d v ℓ (centralConj x q)) =
      fun q => (d : ℂ) * star (o q) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [ho]; rfl
  have hstar : (∫ q, star (o q) ∂μ) = star (∫ q, o q ∂μ) := integral_conj
  rw [he, integral_const_mul, hstar, hint, hv, mul_one, star_mul, star_inv₀,
    show star (d : ℂ) = (d : ℂ) from Complex.conj_ofReal d, mul_comm (star a), ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd.1.ne')]

omit [CharZero F] [μ.IsHaarMeasure] in
theorem IsKPNormalizedCoefficient.vanishing (hf : IsKPNormalizedCoefficient μ π f)
    (hr : 0 < r) (hπ : IsSquareIntegrable π) : HasVanishingNonEllipticOrbitalIntegrals f := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let η : Measure G := Measure.haar
  have : η.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  apply hasVanishingNonEllipticOrbitalIntegrals_of_compatible η
  apply twoBlockConstantTermOrbitalVanishing F r hr η f (hf.continuous hπ.isAdmissible).measurable
  obtain ⟨d,v,ℓ,_,_,rfl⟩ := hf
  intro B hB μU hμU x y
  have hzero := (squareIntegrableCoefficientConstantTerm F r hr π hπ v ℓ B (by omega) μU hμU).2 x y
  let c (w : B.unipotentSubgroup F) := ℓ.val (π (x * w.val * y) v)
  change (∫ w, c w ∂μU) = 0 at hzero
  change (∫ w, (d : ℂ) * star (c w) ∂μU) = 0
  have hstar : (∫ w, star (c w) ∂μU) = star (∫ w, c w ∂μU) := integral_conj
  rw [integral_const_mul, hstar, hzero, star_zero, mul_zero]

end Ordinary

section Cover
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E

omit [CharZero F] [NeZero n] in
theorem exists_kpNormalizedCoverCoefficient (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel _
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (ρ : Representation ℂ E V),
      IsSquareIntegrableModCenter ρ μ → ρ.IsIrreducible → ∃ u, IsKPNormalizedCoefficient μ ρ u := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ ρ hρ hi
  obtain ⟨d, hd⟩ := exists_kpCentralFormalDegree σ D hn μ ρ hρ hi
  obtain ⟨v, ℓ, hv⟩ := exists_normalized_ellipticTestCoefficient_pair ρ hρ.1 hi
  exact ⟨_, d, v, ℓ, hd, hv, rfl⟩

/-- The normalized genuine coefficient has the required elliptic average
and all its good nonelliptic orbital integrals vanish. -/
theorem IsKPNormalizedCoefficient.coverOrbits (hr : 0 < r) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace Q := borel _
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (ρ : Representation ℂ E V)
      (hρ : IsSquareIntegrableModCenter ρ μ), (∀ a x, ρ (inl σ a) x = (ε.val a : ℂ) • x) →
      ∀ u, IsKPNormalizedCoefficient μ ρ u →
        HasKPEllipticCharacterAverage (fun y => IsRegularElliptic (projection σ y)) μ ρ hρ.1 1 u ∧
        HasVanishingNonEllipticCoverOrbitalIntegrals σ u := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ ρ hρ hg u hu
  obtain ⟨d,v,ℓ,hd,hv,rfl⟩ := hu
  have := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨η, hη, hrη, _⟩ := exists_haar_kpWindowCentralMeasure σ D hr hn μ
  refine ⟨?_, HasZeroKPNonellipticOrbits.vanishing σ D η
    (hasZeroKPNonellipticOrbits_of_squareIntegrable σ D hr hn ε μ ρ hρ hg η d v ℓ)⟩
  intro y hy a ha
  rw [one_mul]
  obtain ⟨U, hU, hyU, B, hB, hcont⟩ :=
    hasBoundedContinuousOrbitalAverage_of_kpSquareIntegrable σ D hr hn
      (fun a => Subtype.ext a.property) ε μ (SmoothRep.of ρ hρ.1.1) hg hρ v ℓ y hy
  exact integral_ellipticTestCoefficient_centralConj ρ d v ℓ μ hd hρ.1 hv ha η U hU hyU B hB hcont

end Cover

end Langlands.KazhdanPatterson
