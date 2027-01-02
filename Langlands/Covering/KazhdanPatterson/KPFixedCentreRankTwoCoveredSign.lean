import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoSign
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoRigidity

/-! # Simultaneous sign tests on the elliptic power locus -/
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

/-- For a discrete ordinary target with a prescribed lift, one test on the
elliptic power locus separates that lift by sign from a finite list of
characters in the same sector which do not lift to the target. -/
def HasKPEllipticSignTests {r : ℕ} (hn : (n : F) ≠ 0)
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
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ σ.Extension V) (π : Representation ℂ (GeneralLinear r F) W)
    (hl : IsKPCharacterLiftWithCentre hn κ H c D ε Ω ρ π), IsEssentiallySquareIntegrable π →
    ∀ {I : Type} [Fintype I] (χ : I → Distribution σ.Extension),
    (∀ i, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (τ : Representation ℂ σ.Extension U)
      (ha : IsAdmissible τ), τ.IsIrreducible ∧
      (∀ a : rootsOfUnity n F, ∀ v, τ (inl σ a) v = (ε.val a : ℂ) • v) ∧
      HasScalarCharacter τ (Subgroup.center σ.Extension).subtype Ω ∧
      ¬ IsKPCharacterLift hn κ H c D ε τ π ∧ Character.distribution ν τ ha = χ i) →
    ∃ g : SchwartzBruhat σ.Extension, Function.support g ⊆ kpEllipticPowerLocus σ ∧
      Character.distribution ν ρ hl.2.2.2.2.choose g = 1 ∧ ∀ i, (χ i g).re ≤ 0

variable [CharZero F]
local notation "G" => GeneralLinear 2 F

/-- The untwisted rank-two correspondence gives lifts for the entire list.
The same transfer realizes all entries of the ordinary sign test. -/
theorem HasKPEllipticSignTests.rankTwo (hm : KPMetaplecticCorrespondenceStatement)
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    ∀ (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H 0))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)), HasKPEllipticSignTests hn κ H 0 D ε := by
  intro κ D ε
  let σ := κ.pointwiseMul (determinantTwist H 0)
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
  intro ν _ Ω V W _ _ _ _ ρ π hl hsq I _ χ hχ
  have hps := rankTwoPrincipalSeries_of_metaplectic hm kpGoodRegularSupport
    kpCoverInducedCharacterFormula kpCharacterLocalIntegrability
  have hloc := rankTwoLocalCorrespondence_of_principalSeries kpQuasicuspidalSquareIntegrability hm
    kpStarCharacterDetermination hps
  let μ : Measure G := Measure.haar
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin 2 → Fˣ) : κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hσ (t u : Fin 2 → Fˣ) : σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    dsimp only [σ]
    rw [CentralTwoCocycle.pointwiseMul_apply,hK,determinantTwist_apply,zpow_zero,mul_one]
  have models (i : Option I) : ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
      (_ : AddCommGroup B) (_ : Module ℂ B) (M : Representation ℂ σ.Extension A)
      (N : Representation ℂ G B) (ha : IsAdmissible M) (hb : IsAdmissible N),
      IsKPCharacterLiftWithCentre hn κ H 0 D ε Ω M N ∧
      (i = none → Character.distribution ν M ha = Character.distribution ν ρ hl.2.2.2.2.choose ∧
        Character.distribution μ N hb = Character.distribution μ π hsq.isAdmissible) ∧
      ∀ j, i = some j → Character.distribution ν M ha = χ j ∧ ¬ Nonempty (N.Equiv π) := by
    cases i with
    | none =>
      exact ⟨V,W,_,_,_,_,ρ,π,hl.2.2.2.2.choose,hsq.isAdmissible,hl,fun _ => ⟨rfl,rfl⟩,fun _ h => nomatch h⟩
    | some i =>
      obtain ⟨U,_,_,τ,ha,hi,hg,hz,hnl,he⟩ := hχ i
      let L : KPGenuineSmoothRep.{0,0} σ D.topology ε := ⟨SmoothRep.of τ ha.1,hg⟩
      obtain ⟨Z,_,_,ξ,hξ,_⟩ := (hloc F n hζ hn hA H hH hc ψ hψ D ε).1 L hi ha
      refine ⟨U,Z,_,_,_,_,τ,ξ,ha,hξ.2.2.2.choose_spec.choose,⟨hz,hξ⟩,(fun h => nomatch h),?_⟩
      rintro j h
      cases h
      exact ⟨he,fun h => hnl (hξ.of_equiv_right h.some)⟩
  choose A B a b d e M N ha hb hh using models
  have hroot (i : Option I) : ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter (N i) GeneralLinear.scalar ω ∧
      ∀ z : rootsOfUnity n F, ω z.val = 1 := by
    have h := (hh i).1
    obtain ⟨ω,hω⟩ := exists_hasScalarCharacter_generalLinear (N i) (hb i) h.2.2.2.1
    let L : KPGenuineSmoothRep.{0,0} σ D.topology ε := ⟨SmoothRep.of (M i) (ha i).1,h.2.2.1⟩
    have hp := IsKPCharacterLift.scalarPower_of_support hn H 0 kpGoodRegularSupport
      kpCharacterLocalIntegrability hζ hH (by decide : 0 < 2) hc ψ hψ hA D ε Ω L h.2 hω h.1
    exact ⟨ω,hω,fun z => eq_one_of_scalarPowerLift_compatibility σ hA hp z.val z.property⟩
  obtain ⟨f,hf,h1,hsign⟩ := exists_rankTwoEllipticSignTest μ hl.2.2.2.1 hsq N
    (fun i => (hh i).1.2.2.2.1) hb
  obtain ⟨g,hg,hv⟩ := exists_kpEllipticPowerTest hn hζ κ H 0 (by decide : 0 < 2) hH hσ ε D ν μ
    M N ha hb (fun i => (hh i).1.2) hroot f (kpVanishing_of_ellipticSupport hf)
  refine ⟨g,hg,?_,fun i => ?_⟩
  · obtain ⟨ht,ho⟩ := (hh none).2.1 rfl
    rw [← ht,hv none,ho,h1]
  obtain ⟨ht,hn⟩ := (hh (some i)).2.2 i rfl
  rw [← ht,hv]
  rcases hsign (some i) hn with he|he <;> simp [he]

end Langlands.KazhdanPatterson
