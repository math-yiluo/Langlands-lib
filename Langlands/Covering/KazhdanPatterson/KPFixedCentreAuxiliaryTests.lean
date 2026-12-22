import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspidalTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticValue
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Auxiliary comparison pairs for fixed-level selection -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)
open _root_.MeasureTheory HarmonicAnalysis Hecke
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n r : ℕ}
local notation "G" => GeneralLinear r F

/-- A translate of an indicator with a period controlling every coprime power. -/
def IsKPEllipticPeriodTest (σ : CentralTwoCocycle G (rootsOfUnity n F)) [TopologicalSpace σ.Extension]
    [IsTopologicalGroup σ.Extension] (f : SchwartzBruhat σ.Extension) : Prop :=
  ∃ (L : OpenSubgroup σ.Extension) (hL : IsCompact (L : Set σ.Extension))
    (g : σ.Extension) (w : Subgroup.center σ.Extension) (l : ℕ),
    IsKPEllipticPeriod σ L g w l ∧ f = TestFunction.leftTranslate g (TestFunction.subgroupIndicator L hL)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) (c : ℤ)
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
local notation "κ" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "T" => CentralTwoCocycle.pointwiseMul κ (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E
variable (D : LocalSplitData (projection
    (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c)))) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) V)
  (π : Representation ℂ (GeneralLinear r F) W) (Ω : Subgroup.center
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) →* ℂˣ)
  (hl : IsKPCharacterLiftWithCentre hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε Ω ρ π) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)

include hH hr hψ hl hu
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- At the supercuspidal place the selecting inverse coefficient and a
nonzero linear trace can be achieved for the prescribed Haar measures. -/
theorem IsKPCharacterLiftWithCentre.selectingComparison
    (hdiag : ∀ x y : Fin r → Fˣ, (T) (diagonalUnits x, diagonalUnits y) = torusPairing H c x y)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π GeneralLinear.scalar ω) (ho : IsOpen (ω.ker : Set Fˣ))
    (hε : ∀ a, Ω ⟨inl T a,(T).inl_mem_center a⟩ = ε.val a)
    (hp : ∀ a h, Ω ⟨scalarPowerLift T n a,h⟩ = ω a) (hsc : IsSupercuspidal π) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace E := borel _
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (m : Measure Fˣ) [m.IsHaarMeasure]
      (p : Measure Z) [p.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
      (P Q : Prop), ¬Q → ∃ u : KPComparisonPair hn κ H c ε m p ω P Q,
      Character.distribution μ π hsc.1 u.f ≠ 0 ∧ IsKPInverseCoefficient ρ (centerAverage p Ω u.ft) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := LocalFieldTopology.t2Space F
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ m hm p hν μ hμ P Q hq
  let e := scalarCenterContinuousEquiv (R := F) hr
  let χ := ω.comp e.symm.toMonoidHom
  have hχ : HasCentralCharacterRep π χ := by
    intro z x
    obtain ⟨a,rfl⟩ := e.surjective z
    change π (scalar a) x = (ω (e.symm (e a)) : ℂ) • x
    rw [e.symm_apply_apply, hω]
  have hu' (z) : ‖(χ z : ℂ)‖ = 1 := by
    change ‖(ω (e.symm z) : ℂ)‖ = 1
    rw [← hp _ (scalarPowerLift_mem_center T n hA _)]
    exact hu _
  have htr (z : rootsOfUnity n F) : ω z = 1 := eq_one_of_scalarPowerLift_compatibility T hA
    (fun a => hp a (scalarPowerLift_mem_center T n hA a)) z.val z.property
  have hqc := IsKPCharacterLift.quasicuspidal hζ hn hA H hH hr c hc ψ hψ D ε hl.2 hsc
  have := e.isHaarMeasure_map m
  obtain ⟨l,y,htrace,hinv,hpair⟩ := hl.exists_selectingWindowPair hζ hr hH hdiag hω htr
    hχ hu' hu hsc hqc μ (m.map e) p
  obtain ⟨u,he,hav⟩ := IsKPCuspWindowPair.comparison hn κ H c hr hζ hH hdiag D ε ω ho Ω hε hp
    m p l y hpair P Q hq
  exact ⟨u, by rw [he]; exact htrace, by rw [hav]; exact hinv⟩

/-- At the second place choose a periodic test covered by the given
power comparison data and detecting the discrete series on the linear side. -/
theorem IsKPCharacterLiftWithCentre.periodicComparison [Fintype (rootsOfUnity n F)]
    (hsq : IsEssentiallySquareIntegrable π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace E := borel _
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (m : Measure Fˣ) [m.IsHaarMeasure] (p : Measure Z)
      (ν : Measure E) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
      (ω : Fˣ →* ℂˣ) (P Q : Prop), ¬P → HasKPPowerComparisonTests hn κ H c ε m p ω →
      ∃ y : KPComparisonPair hn κ H c ε m p ω P Q,
        Character.distribution μ π hsq.isAdmissible y.f ≠ 0 ∧ IsKPEllipticPeriodTest T y.ft := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ m _ p ν hν μ _ ω P Q hp hpair
  have ha : IsAdmissible ρ := hl.2.2.2.2.choose
  obtain ⟨_,_,_,_,hall⟩ := exists_kpEllipticIndicatorPair hζ hn hA H hH hr c hc ψ hψ D m ν ε
  obtain ⟨_,f,_,hf,_,_,he,hh⟩ := hall Ω hu (I := Unit) (fun _ => ρ) (fun _ => π)
    (fun _ => ha) (fun _ => hsq.isAdmissible) (fun _ => hl) (fun _ => hsq) () Set.univ
    ⟨{()},fun _ _ => ⟨(),Finset.mem_singleton_self _,⟨Representation.Equiv.refl _⟩⟩⟩
  have hne : Character.distribution ν ρ ha f ≠ 0 := by
    refine (he ()).trans_ne (mul_ne_zero (kpTraceTransferFactor_ne_zero (F := F) (n := n) r c)
      ((hh () (Set.mem_univ _)).trans_ne ?_))
    rw [ite_eq_left ⟨Representation.Equiv.refl _⟩]
    exact one_ne_zero
  have hstar := hasKPEllipticStarValue_of_trace hζ hn hA H hH hr c hc ψ hψ D ν ε ρ ha
    hl.2.1 hl.2.2.1 f hf hne
  obtain ⟨L,hL,g,w,l,hper,hg⟩ := exists_kpEllipticPeriod_of_star hr hn κ H c D ν ρ ha hstar
  let u := TestFunction.leftTranslate g (TestFunction.subgroupIndicator L hL)
  have hu' : Function.support u ⊆ kpEllipticPowerLocus T := by
    apply kpCosetTest_support
    simpa only [pow_one] using hper.2.2 1 (Nat.coprime_one_left l)
  have hreg : Function.support u ⊆ kpRegularPowerLocus T := fun _ hy => ⟨(hu' hy).1.1,(hu' hy).2⟩
  obtain ⟨y,hy,hpull⟩ := hpair.1 P Q hp u hreg (fun _ => hu')
  refine ⟨y,?_,L,hL,g,w,l,hper,hy⟩
  obtain ⟨α,hα,ht⟩ := kpTrace_of_characterLift hn κ H c ε D ν
  have htrace := ht ρ π ha hsq.isAdmissible hl.2 u (fun _ hy => hreg hy) y.f hpull
  have hnz := right_ne_zero_of_mul (htrace.symm.trans_ne hg)
  intro hzero
  apply hnz
  have hscale : α = Measure.haarScalarFactor α μ • μ := Measure.isMulLeftInvariant_eq_smul _ _
  calc
    _ = (Measure.haarScalarFactor α μ : ℂ) * Character.distribution μ π hsq.isAdmissible y.f := by
      rw [← distribution_smul_measure μ π hsq.isAdmissible]
      congr 2
    _ = 0 := by rw [hzero, mul_zero]

end Langlands.KazhdanPatterson
