import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoAlternative
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOppositeRays
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPair
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestRows
import Langlands.Covering.KazhdanPatterson.KPRankTwoJacquetModel
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaProof
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationProof

/-! # Transferring positive elliptic trace ratios in rank two -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)
open HarmonicAnalysis _root_.MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The positive rational elliptic ray through a prescribed discrete
lift forces the same lift for any genuine irreducible in its sector. -/
def HasKPEllipticRayRigidity {r : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  let σ := κ.pointwiseMul (determinantTwist H c)
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  letI : MeasurableSpace σ.Extension := borel _
  haveI : BorelSpace σ.Extension := ⟨rfl⟩
  ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (Ω : Subgroup.center σ.Extension →* ℂˣ)
    {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ σ.Extension V)
    (π : Representation ℂ (GeneralLinear r F) W) (τ : Representation ℂ σ.Extension U)
    (hl : IsKPCharacterLiftWithCentre hn κ H c D ε Ω ρ π),
    IsEssentiallySquareIntegrable π → τ.IsIrreducible → ∀ (ha : IsAdmissible τ),
    (∀ a : rootsOfUnity n F, ∀ v, τ (inl σ a) v = (ε.val a : ℂ) • v) →
    HasScalarCharacter τ (Subgroup.center σ.Extension).subtype Ω →
    HasKPPositiveRationalRay (kpEllipticPowerLocus σ)
      (Character.distribution ν ρ hl.2.2.2.2.choose) (Character.distribution ν τ ha) →
    IsKPCharacterLift hn κ H c D ε τ π

variable [CharZero F]
local notation "G" => GeneralLinear 2 F

/-- For two known rank-two lifts a positive rational trace ratio on the
elliptic power locus recovers the ordinary target, for every twist. -/
theorem rankTwo_lift_of_positive_ray
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (Ω : Subgroup.center σ.Extension →* ℂˣ)
      {V W U Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
      (ρ : Representation ℂ σ.Extension V) (π : Representation ℂ G W)
      (τ : Representation ℂ σ.Extension U) (ξ : Representation ℂ G Z)
      (hl : IsKPCharacterLiftWithCentre hn κ H c D ε Ω ρ π)
      (hl' : IsKPCharacterLiftWithCentre hn κ H c D ε Ω τ ξ),
      IsEssentiallySquareIntegrable π → HasKPPositiveRationalRay (kpEllipticPowerLocus σ)
        (Character.distribution ν ρ hl.2.2.2.2.choose) (Character.distribution ν τ hl'.2.2.2.2.choose) →
      Nonempty (ξ.Equiv π) ∧ IsKPCharacterLift hn κ H c D ε τ π := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν _ Ω V W U Z _ _ _ _ _ _ _ _ ρ π τ ξ hl hl' hsq hray
  let μ : Measure G := Measure.haar
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin 2 → Fˣ) : κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hσ (t u : Fin 2 → Fˣ) : σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [σ]
    rw [CentralTwoCocycle.pointwiseMul_apply,hK,determinantTwist_apply,
      determinant_diagonalUnits,determinant_diagonalUnits,torusPairing_apply,
      zpow_zero,mul_one,torusPairing_apply]
    rfl
  let θ := Character.distribution ν ρ hl.2.2.2.2.choose
  let θ' := Character.distribution ν τ hl'.2.2.2.2.choose
  have haξ := hl'.2.2.2.2.choose_spec.choose
  let Θ := Character.distribution μ π hsq.isAdmissible
  let Θ' := Character.distribution μ ξ haξ
  have pair (i : Bool) : ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
      (_ : AddCommGroup B) (_ : Module ℂ B) (M : Representation ℂ σ.Extension A)
      (N : Representation ℂ G B) (ha : IsAdmissible M) (hb : IsAdmissible N),
      IsKPCharacterLiftWithCentre hn κ H c D ε Ω M N ∧
      Character.distribution ν M ha = (if i then θ else θ') ∧
      Character.distribution μ N hb = (if i then Θ else Θ') := by
    cases i
    · exact ⟨U,Z,_,_,_,_,τ,ξ,hl'.2.2.2.2.choose,haξ,hl',rfl,rfl⟩
    exact ⟨V,W,_,_,_,_,ρ,π,hl.2.2.2.2.choose,hsq.isAdmissible,hl,rfl,rfl⟩
  choose A B a b d e M N ha hb hm using pair
  have hroot (i : Bool) : ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter (N i) GeneralLinear.scalar ω ∧
      ∀ z : rootsOfUnity n F, ω z.val = 1 := by
    have h := (hm i).1
    obtain ⟨ω,hω⟩ := exists_hasScalarCharacter_generalLinear (N i) (hb i) h.2.2.2.1
    let L : KPGenuineSmoothRep.{0,0} σ D.topology ε := ⟨SmoothRep.of (M i) (ha i).1,h.2.2.1⟩
    have hp := IsKPCharacterLift.scalarPower_of_support hn H c kpGoodRegularSupport
      kpCharacterLocalIntegrability hζ hH (by decide : 0 < 2) hc ψ hψ hA D ε Ω L h.2 hω h.1
    exact ⟨ω,hω,fun z => eq_one_of_scalarPowerLift_compatibility σ hA hp z.val z.property⟩
  obtain ⟨_,s,hs,he⟩ := hray
  have hg (f : SchwartzBruhat G) (hf : IsEllipticSupported f) : Θ' f = (s : ℂ) * Θ f := by
    obtain ⟨g,hg,hv⟩ := exists_kpEllipticPowerTest hn hζ κ H c (by decide : 0 < 2) hH hσ ε D ν μ
      M N ha hb (fun i => (hm i).1.2) hroot f (kpVanishing_of_ellipticSupport hf)
    have hw (i : Bool) : (if i then θ else θ') g = (if i then Θ else Θ') f := by
      rw [← (hm i).2.1,← (hm i).2.2]
      exact hv i
    exact (hw false).symm.trans ((he g hg).trans (congrArg (fun z => (s : ℂ) * z) (hw true)))
  obtain ⟨⟨E⟩,_⟩ := rankTwo_equiv_of_positive_elliptic_trace μ hl'.2.2.2.1 haξ hl.2.2.2.1 hsq
    (show 0 < (s : ℝ) by exact_mod_cast hs) (fun f hf => by rw [Complex.ofReal_ratCast]; exact hg f hf)
  exact ⟨⟨E⟩,hl'.2.of_equiv_right E⟩

/-- For twist zero, discrete correspondence supplies the competing lift
through the rank-two local theorem. -/
theorem HasKPEllipticRayRigidity.rankTwo (hm : KPMetaplecticCorrespondenceStatement)
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    ∀ (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H 0))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)), HasKPEllipticRayRigidity hn κ H 0 D ε := by
  intro κ D ε
  let σ := κ.pointwiseMul (determinantTwist H 0)
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro ν _ Ω V W U _ _ _ _ _ _ ρ π τ hl hsq hi ha hg hz h
  have hps := rankTwoPrincipalSeries_of_metaplectic hm kpGoodRegularSupport
    kpCoverInducedCharacterFormula kpCharacterLocalIntegrability
  have hloc := rankTwoLocalCorrespondence_of_principalSeries kpQuasicuspidalSquareIntegrability hm
    kpStarCharacterDetermination hps
  let L : KPGenuineSmoothRep.{0,0} σ D.topology ε := ⟨SmoothRep.of τ ha.1,hg⟩
  obtain ⟨Z,_,_,ξ,hξ,_⟩ := (hloc F n hζ hn hA H hH hc ψ hψ D ε).1 L hi ha
  exact (rankTwo_lift_of_positive_ray hζ hn hA H hH 0 hc ψ hψ D ε ν Ω ρ π τ ξ hl ⟨hz,hξ⟩ hsq h).2

end Langlands.KazhdanPatterson
