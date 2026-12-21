import Langlands.Covering.KazhdanPatterson.KPFixedCentreCentralClasses
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchedWindows
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarMatch
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePseudoTests
import Langlands.Covering.KazhdanPatterson.KPTraceLocalComparison
import Langlands.Covering.KazhdanPatterson.KPTwoBlockOrbitalVanishing
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.GroupTheory.ProPCharacters

/-! # From a fixed central average to a supercuspidal comparison pair -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis JacquetLanglands GeneralLinear BaseChange
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl inl_mul_sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "P" => MonoidHom.range (powMonoidHom (α := Fˣ) n)

section Classes
variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
local notation "E" => σ.Extension

/-- Determinant class of a covered element modulo powers of the cover degree. -/
def kpCoverDetClass : E →* Fˣ ⧸ P :=
  (QuotientGroup.mk' P).comp (determinant.comp (projection σ))

theorem kpCoverDetClass_eq_one (x : E) :
    kpCoverDetClass σ x = 1 ↔ x ∈ determinantPowerPreimage σ n :=
  QuotientGroup.eq_one_iff (determinant (projection σ x))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn in
theorem isLocallyConstant_kpCoverDetClass :
    letI := D.topology
    IsLocallyConstant (kpCoverDetClass σ) := by
  let := D.topology
  have := D.isTopologicalGroup
  apply ProP.isLocallyConstant_of_isOpen_ker
  apply Subgroup.isOpen_mono (H₁ := determinantPowerPreimage σ n) _
    (determinantPowerPreimageOpenSubgroup n σ hn D).isOpen
  exact fun x hx => MonoidHom.mem_ker.mpr ((kpCoverDetClass_eq_one σ x).mpr hx)

include hn in
private theorem cover_cusp_vanishing [NeZero n] (hr : 0 < r) :
    letI := D.topology
    letI : MeasurableSpace E := borel E
    ∀ f : SchwartzBruhat E, IsCoverSupercuspForm σ f → HasVanishingNonEllipticCoverOrbitalIntegrals σ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro f hf
  let μ : Measure E := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D hn) μ
  apply HasZeroKPNonellipticOrbits.vanishing σ D μ
  apply hasZeroKPNonellipticOrbits_of_twoBlock σ D hn hr μ _ f.continuous.measurable
  intro B hB N
  apply hf B (by omega) (kpRadicalSection σ hn B).range
  · ext x
    constructor
    · rintro ⟨y,⟨u,rfl⟩,rfl⟩
      rw [projection_kpRadicalSection]
      exact u.property
    · intro hx
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,projection_kpRadicalSection σ hn B ⟨x,hx⟩⟩
  · rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩ he
    rw [projection_kpRadicalSection,projection_kpRadicalSection] at he
    exact congrArg (kpRadicalSection σ hn B) (Subtype.ext he : u = v)

include hn in
private theorem translate_cover_cusp :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace E := borel E
    ∀ [Fintype (Fˣ ⧸ P)] (ω : Subgroup.center E →* ℂˣ) (f : SchwartzBruhat E),
      IsCoverSupercuspForm σ f → IsCoverSupercuspForm σ
        (kpCentralClassTest (kpCoverDetClass σ) (isLocallyConstant_kpCoverDetClass σ D hn) ω f) := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro _ ω f hf B hB N hN hi ν hν x y
  have he : N = (kpParabolicTriple σ D hn B).U :=
    (eq_kpRadicalSection_range σ hn B N hN hi).trans (kpParabolicTriple_U σ D hn B).symm
  have hcl : IsClosed (N : Set E) := he.symm ▸ (kpParabolicTriple σ D hn B).closed_U
  refine kpCentralClassTest.constant_term _ _ _ _ hcl ?_ ν (hf B hB N hN hi ν hν) x y
  intro u hu
  have hp : projection σ u ∈ B.unipotentSubgroup F := by rw [← hN]; exact ⟨u,hu,rfl⟩
  change QuotientGroup.mk' P (determinant (projection σ u)) = 1
  rw [B.determinant_eq_one_of_mem_unipotentSubgroup hp,map_one]
end Classes

section Comparison
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "T" => κ.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E

/-- Convert a window pair for one prescribed compatible character to a comparison
pair for the supercuspidal place. Keep its ordinary test and covered central average. -/
theorem IsKPCuspWindowPair.comparison (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (T) (diagonalUnits s, diagonalUnits u) = torusPairing H c s u)
    (D : LocalSplitData (projection T)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ω : Fˣ →* ℂˣ) (hω : IsOpen (ω.ker : Set Fˣ)) (Ω : Z →* ℂˣ)
    (hε : ∀ a, Ω ⟨inl T a,(T).inl_mem_center a⟩ = ε.val a)
    (hp : ∀ a h, Ω ⟨scalarPowerLift T n a,h⟩ = ω a) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    letI : MeasurableSpace E := borel _
    ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
      [MeasurableSpace Fˣ] [BorelSpace Fˣ]
      (μ : Measure Fˣ) (ν : Measure Z) [ν.IsHaarMeasure] (l : SchwartzBruhat G) (y : E → ℂ),
      IsKPCuspWindowPair hn κ H c D ε (μ.map (scalarCenterContinuousEquiv hr)) ν
        (ω.comp (scalarCenterContinuousEquiv hr).symm.toMonoidHom) Ω l y →
      ∀ (p q : Prop), ¬q → ∃ b : KPComparisonPair hn κ H c ε μ ν ω p q,
        b.f = l ∧ centerAverage ν Ω b.ft = centerAverage ν Ω y := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ _ _ μ ν hν l y h p q hq
  obtain ⟨hl,hy,hk,hc,_,hm⟩ := h
  let f : SchwartzBruhat E := ⟨y,hy,hk⟩
  have : (P).FiniteIndex := GaloisCohomology.Local.finiteIndex_range_powMonoidHom hn
  let := Fintype.ofFinite (Fˣ ⧸ P)
  let d := kpCoverDetClass T
  have hd : IsLocallyConstant d := isLocallyConstant_kpCoverDetClass T D hn
  let ft := kpCentralClassTest d hd Ω f
  have ht : IsCoverSupercuspForm T ft := translate_cover_cusp T D hn Ω f hc
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have ho := isOpen_ker_of_scalarPowerLift_compatibility T hA (ωt := Ω)
    (fun z => hp z _) D hr hn hω
  have hcont := continuous_of_isOpen_ker_units Ω ho
  refine ⟨⟨l,ft,?_,fun _ => ⟨?_,ht⟩,fun _ => ⟨?_,cover_cusp_vanishing T D hn hr ft ht⟩,
    fun h => (hq h).elim⟩,rfl,kpCentralClassTest.average d hd Ω f ν hcont⟩
  · intro η he ha x hx m hm₁ hm₂
    have hagree (z : Z) (hz : d z.val = 1) : η z = Ω z := by
      obtain ⟨a,b,h₁,h₂⟩ := exists_scalar_power_of_mem_center_of_det n T H c hdiag hr
        (hilbertNormResiduePairing_skew hζ hH) hn hA (hilbertNormResiduePairing_radical hζ hH)
        z.property ((kpCoverDetClass_eq_one T _).mp hz)
      have hz' : z = (⟨inl T z.val.left,(T).inl_mem_center _⟩ : Z) *
          ⟨_,scalarPowerLift_mem_center T n hA b⟩ := by
        apply Subtype.ext
        change z.val = inl T z.val.left * scalarPowerLift T n b
        rw [scalarPowerLift,h₂,← h₁,inl_mul_sectionMap]
      conv_lhs => rw [hz',map_mul,he,ha]
      conv_rhs => rw [hz',map_mul,hε,hp]
    have hx' : d (kpTwistedStarMap hn κ H c x) = 1 := by
      apply (kpCoverDetClass_eq_one T _).mpr
      change projection T _ ∈ determinantPowerSubgroup n r F
      rw [projection_kpTwistedStarMap,mem_determinantPowerSubgroup,map_pow]
      exact ⟨_,rfl⟩
    have heq := hm x hx m hm₁ hm₂
    rw [centerAverage_scalar] at heq
    refine Eq.trans ?_ heq
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    apply kpCentralClassTest.average_on_kernel d hd Ω f ν hcont η hagree
    have hconj {B A : Type} [Group B] [Group A] (p : B →* A) {t : B} (ht : p t = 1) (u : B) :
        p (u⁻¹ * t * u) = 1 := by rw [map_mul,map_mul,map_inv,ht,mul_one,inv_mul_cancel]
    exact hconj d hx' _
  · exact fun B hB m hm => (hl B hB m hm).2
  · apply hasVanishingNonEllipticOrbitalIntegrals_of_compatible Measure.haar
    exact cuspFormOrbitalVanishing F r hr Measure.haar _ hl

end Comparison
end Langlands.KazhdanPatterson
