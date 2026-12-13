import Langlands.Covering.KazhdanPatterson.KPFixedCentreAdjustment
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof
import Langlands.JacquetLanglands.CentralCharacterCompatibility
import Langlands.BaseChange.PseudoCoefficient

/-! # The ordinary representations at an auxiliary place in a fixed sector -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection)
open KTheory JacquetLanglands BaseChange
open _root_.CategoryTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {I : Type} {W V : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The ordinary witnesses are discrete series in one central character, and
their equivalence detects equivalence on the covered side. -/
def IsKPOrdinaryEllipticFamily {G : Type} [Group G]
    (ρ : ∀ i, Representation ℂ G (V i))
    (π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) : Prop :=
  (∃ χ : Subgroup.center (GeneralLinear r F) →* ℂˣ,
    ∀ i, (π i).IsIrreducible ∧ IsSquareIntegrable (π i) ∧ HasCentralCharacterRep (π i) χ) ∧
  ∀ i j, Nonempty ((π i).Equiv (π j)) → Nonempty ((ρ i).Equiv (ρ j))

set_option maxHeartbeats 2400000

/-- The unitary covered character fixes the ordinary scalar character on
powers. Good regular support also gives character determination in that sector. -/
theorem isKPOrdinaryEllipticFamily_of_lifts [CharZero F] (support : KPGoodRegularSupportStatement)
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
      (∀ i, IsEssentiallySquareIntegrable (π i)) → IsKPOrdinaryEllipticFamily ρ π := by
  intro κ σ D ε Ω hu ρ π hl hs
  let := D.topology
  let L : I → KPGenuineSmoothRep.{0, 0} σ D.topology ε := fun i =>
    ⟨SmoothRep.of (ρ i) (hl i).2.2.2.2.choose.1, (hl i).2.2.1⟩
  constructor
  · by_cases hi : Nonempty I
    · choose ω hω using fun i => exists_hasScalarCharacter_generalLinear (π i)
        (hs i).isAdmissible (hl i).2.2.2.1
      have hp (i : I) := IsKPCharacterLift.scalarPower_of_support hn H c support
        kpCharacterLocalIntegrability hζ hH hr hc ψ hψ hA D ε Ω (L i) (hl i).2 (hω i) (hl i).1
      let e := splitScalarCenter (F := F) hr
      refine ⟨(ω hi.some).comp e.symm.toMonoidHom, fun i => ⟨(hl i).2.2.2.1, ?_, ?_⟩⟩
      · exact (squareIntegrable_of_unitary_scalarCharacter hr (hl i).2.2.2.1 (hs i) (hω i)
          (fun z => by rw [← hp i z]; exact hu _)).1
      · intro z x
        obtain ⟨a, rfl⟩ := e.surjective z
        change π i (scalar a) x = (ω hi.some (e.symm (e a)) : ℂ) • x
        rw [e.symm_apply_apply, hω i, ← hp i, hp hi.some]
    · exact ⟨1, fun i => (hi ⟨i⟩).elim⟩
  · rintro i j ⟨e⟩
    have huniq := kpCoverLiftUniqueness_of_starCharacterDetermination
      (kpStarCharacterDeterminationReduction support kpCharacterLocalIntegrability)
    obtain ⟨u⟩ := huniq F n hζ hn hA H hH r hr c hc ψ hψ D ε Ω (L i) (L j) (W j) (π j)
      (hl i).1 (hl j).1 ((hl i).2.of_equiv_right e) (hl j).2
    exact ⟨SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso u)⟩

end Langlands.KazhdanPatterson
