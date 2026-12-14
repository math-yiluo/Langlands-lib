import Langlands.Covering.KazhdanPatterson.KPFixedCentreVisibility
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetection
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPWeakLinearLiftUniquenessProof

/-! # Equivalence of the covered and ordinary auxiliary components -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory JacquetLanglands BaseChange MeasureTheory HarmonicAnalysis
open _root_.CategoryTheory
open scoped Classical

attribute [local instance] trivialCoefficientAction
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {I : Type} {W V : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The irreducible discrete series witnesses in a single ordinary central
character have exactly the same equivalence classes as the covered family. -/
def HasKPFixedCentreTypeEquivalence {G : Type} [Group G]
    (ρ : ∀ i, Representation ℂ G (V i))
    (π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) : Prop :=
  IsKPOrdinaryEllipticFamily ρ π ∧
  ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → Nonempty ((π i).Equiv (π j))

set_option maxHeartbeats 2600000 in
/-- In a fixed unitary sector, character lifts to essentially square-integrable
representations have identical equivalence relations on the two sides. -/
theorem hasKPFixedCentreTypeEquivalence_of_lifts [CharZero F]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup.center σ.Extension →* ℂˣ), (∀ z, ‖(Ω z : ℂ)‖ = 1) →
    ∀ (ρ : ∀ i, Representation ℂ σ.Extension (V i))
      (π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)),
      (∀ i, IsKPCharacterLiftWithCentre hn κ H c D ε Ω (ρ i) (π i)) →
      (∀ i, IsEssentiallySquareIntegrable (π i)) → HasKPFixedCentreTypeEquivalence ρ π := by
  intro κ σ D ε Ω hu ρ π hl hs
  refine ⟨isKPOrdinaryEllipticFamily_of_lifts kpGoodRegularSupport hζ hn hA H hH hr c hc ψ hψ
    D ε Ω hu ρ π hl hs, ?_⟩
  let := D.topology
  let L : I → KPGenuineSmoothRep.{0, 0} σ D.topology ε := fun i =>
    ⟨SmoothRep.of (ρ i) (hl i).2.2.2.2.choose.1, (hl i).2.2.1⟩
  choose ω hω using fun i => exists_hasScalarCharacter_generalLinear (π i)
    (hs i).isAdmissible (hl i).2.2.2.1
  have hw (i : I) (a : rootsOfUnity n F) : ω i a.val = 1 := by
    have hp := IsKPCharacterLift.scalarPower_of_support hn H c kpGoodRegularSupport
      kpCharacterLocalIntegrability hζ hH hr hc ψ hψ hA D ε Ω (L i) (hl i).2 (hω i) (hl i).1
    exact eq_one_of_scalarPowerLift_compatibility σ hA hp a.val a.property
  rintro i j ⟨e⟩
  apply kpWeakLinearLiftUniqueness F n hζ hn hA H hH r hr c hc ψ hψ D ε (L i) (L i)
    (isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (Iso.refl _))
    (W i) (π i) (W j) (π j) (ω i) (ω j) (hs i) (hω i) (hw i) (hs j) (hω j) (hw j) (hl i).2
  exact (hl j).2.of_equiv_left e.symm

namespace HasKPFixedCentreTypeEquivalence

variable {G : Type} [Group G] {ρ : ∀ i, Representation ℂ G (V i)}
  {π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)}
  [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]

omit [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)] in
theorem equiv_iff (h : HasKPFixedCentreTypeEquivalence ρ π) (i j : I) :
    Nonempty ((π i).Equiv (π j)) ↔ Nonempty ((ρ i).Equiv (ρ j)) :=
  ⟨h.1.2 i j, h.2 i j⟩

/-- The matrix of ordinary pseudo-coefficient traces is the exact indicator
of equivalence of the covered representations. -/
theorem traceMatrix [CharZero F] (h : HasKPFixedCentreTypeEquivalence ρ π) (hr : 0 < r)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] :
    HasKPAuxiliaryTraceMatrix μ ρ π (fun t i => if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0) := by
  obtain ⟨w, hw⟩ := h.1.exists_traceMatrix hr μ
  obtain ⟨χ, ha, f, hf, he⟩ := hw.2.2
  have heq : w = fun t i => if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0 := by
    funext t i
    simp only [he, hf.2, h.equiv_iff]
  rwa [← heq]

/-- On a supercuspidal row the exact indicator can be obtained with a first-place test. -/
theorem first_iff [CharZero F] (h : HasKPFixedCentreTypeEquivalence ρ π) (hr : 0 < r)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ha : ∀ i, IsAdmissible (π i)) (t : I) :
    (∃ g : SchwartzBruhat (GeneralLinear r F), HasVanishingNonEllipticOrbitalIntegrals g ∧
      IsGLSupercuspForm g ∧ ∀ i, Character.distribution μ (π i) (ha i) g =
        if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0) ↔ GeneralLinear.IsSupercuspidal (π t) := by
  obtain ⟨χ, hc⟩ := h.1.1
  rw [← hasKPFirstTraceRow_iff μ hr π ha (fun i => (hc i).1) (fun i => (hc i).2.2) t]
  simp only [HasKPFirstTraceRow, RealizesKPTraceRow, h.equiv_iff, Set.mem_univ, true_implies,
    false_implies, true_and]

/-- For the second place, it suffices to have finitely many covered types
among the indices where traces are prescribed. -/
theorem second [CharZero F] (h : HasKPFixedCentreTypeEquivalence ρ π) (hr : 0 < r)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (ha : ∀ i, IsAdmissible (π i))
    (t : I) (A : Set I) (hfin : ∃ S : Finset I, ∀ i ∈ A, ∃ j ∈ S, Nonempty ((ρ i).Equiv (ρ j))) :
    ∃ g : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported g ∧
      RealizesKPTraceRow μ π ha t A False True g ∧
      ∀ i ∈ A, Character.distribution μ (π i) (ha i) g =
        if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0 := by
  obtain ⟨χ, hc⟩ := h.1.1
  obtain ⟨f, hf⟩ := exists_kpAuxiliaryPseudoFamily μ π ha hr (fun i => (hc i).1)
    (fun i => (hc i).2.1) χ (fun i => (hc i).2.2)
  obtain ⟨g, hg, he⟩ := hf.exists_regularTraceRow hr (fun i => (hc i).1) t A
    (by simpa only [h.equiv_iff] using hfin)
  refine ⟨g, hg, he, fun i hi => ?_⟩
  simp only [he.2.2.2 i hi, h.equiv_iff]

end HasKPFixedCentreTypeEquivalence
end Langlands.KazhdanPatterson
