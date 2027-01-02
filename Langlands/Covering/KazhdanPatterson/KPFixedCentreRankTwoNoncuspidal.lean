import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoParameters
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticValue
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoRigidity
import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniqueness

/-! # Visible characters admitting nonsupercuspidal ordinary lifts -/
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

/-- In each fixed central sector, only finitely many different characters
detected on the elliptic power locus admit nonsupercuspidal ordinary lifts. -/
def HasKPFiniteNoncuspidalTraces {r : ℕ} (hn : (n : F) ≠ 0)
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
    {I : Type} {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ρ : ∀ i, Representation ℂ σ.Extension (V i))
    (π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) (ha : ∀ i, IsAdmissible (ρ i)),
    (∀ i, IsKPCharacterLiftWithCentre hn κ H c D ε Ω (ρ i) (π i)) →
    (∀ i, ¬ GeneralLinear.IsSupercuspidal (π i)) →
    (∀ i, ∃ g : SchwartzBruhat σ.Extension, Function.support g ⊆ kpEllipticPowerLocus σ ∧
      Character.distribution ν (ρ i) (ha i) g ≠ 0) →
    Function.Injective (fun i => Character.distribution ν (ρ i) (ha i)) → Finite I

variable [CharZero F]

/-- For the rank-two Steinberg construction this finiteness holds for
every determinant twist and only uses the given lifts. -/
theorem HasKPFiniteNoncuspidalTraces.rankTwo
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      HasKPFiniteNoncuspidalTraces hn κ H c D ε := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro ν _ Ω I V W _ _ _ _ ρ π ha hl hnsc hv hinj
  cases isEmpty_or_nonempty I with
  | inl h => exact inferInstance
  | inr h =>
    let L : I → KPGenuineSmoothRep.{0,0} σ D.topology ε := fun i =>
      ⟨SmoothRep.of (ρ i) (ha i).1,(hl i).2.2.1⟩
    have hir (i : I) := (hl i).2.2.2.1
    have had (i : I) := (hl i).2.2.2.2.choose_spec.choose
    choose ω hω using fun i => exists_hasScalarCharacter_generalLinear (π i) (had i) (hir i)
    have hp (i : I) := IsKPCharacterLift.scalarPower_of_support hn H c kpGoodRegularSupport
      kpCharacterLocalIntegrability hζ hH (by decide : 0 < 2) hc ψ hψ hA D ε Ω (L i) (hl i).2 (hω i) (hl i).1
    refine finite_of_rankTwoExceptionalTargets (ω h.some) π hir ?_ ?_ ?_
    · intro i z x
      rw [hω i,← hp i,hp h.some]
    · intro i
      rcases rankTwo_target_dichotomy (hir i) (had i) (hnsc i) with ⟨χ,ho,_,⟨e⟩⟩|he
      · obtain ⟨g,hg,hg'⟩ := hv i
        obtain ⟨x,hx,a,ha',hx'⟩ := hasKPEllipticStarValue_of_trace hζ hn hA H hH (by decide : 0 < 2)
          c hc ψ hψ D ν ε (ρ i) (ha i) (hl i).2.1 (hl i).2.2.1 g hg hg'
        have htr (z : rootsOfUnity n F) : ω i z = 1 :=
          eq_one_of_scalarPowerLift_compatibility σ hA (hp i) z.val z.property
        have hprin := (hl i).2.of_equiv_right e
        have heq := hprin.elliptic hζ hH (by decide) hψ
          ((hω i).of_injective e.symm.toIntertwiningMap e.symm.injective) htr hx hx'
          (rankTwoLinearPrincipal_elliptic_zero χ ho (kpTrace_elliptic_of_power x hx))
        simp only [mul_zero] at heq
        exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx.1).ne') ha' heq).elim
      exact he
    · rintro i j ⟨e⟩
      have hu := kpCoverLiftUniqueness_of_starCharacterDetermination kpStarCharacterDetermination
      obtain ⟨u⟩ := hu F n hζ hn hA H hH 2 (by decide) c hc ψ hψ D ε Ω (L i) (L j) (W j) (π j)
        (hl i).1 (hl j).1 ((hl i).2.of_equiv_right e) (hl j).2
      exact hinj (Character.distribution_eq_of_equiv ν (ha i) (ha j)
        (SmoothRep.equivOfIso ((_root_.CategoryTheory.ObjectProperty.ι _).mapIso u)))

end Langlands.KazhdanPatterson
