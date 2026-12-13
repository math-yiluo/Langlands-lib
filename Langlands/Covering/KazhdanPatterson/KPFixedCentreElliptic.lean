import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatching
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedNormalization
import Langlands.JacquetLanglands.CentralCharacterCompatibility

/-! # Essentially square-integrable local targets with prescribed adelic centre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Classification (HasScalarCharacter)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c hc ρ hJ s hs v

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  {ε : rootsOfUnity n K →* ℂˣ} {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  {Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ}

set_option maxHeartbeats 1800000

variable [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r'}
  {e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W}

open _root_.CategoryTheory

variable (hε : Function.Injective ε)
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v ε hε

/-- Existence of a square-integrable lift with prescribed character on the full
centre of the twisted cover and uniqueness up to isomorphism among essentially
square-integrable lifts with that character. -/
def HasUniqueKPFixedCentreEllipticLift {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ωt : Subgroup.center (κ.pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  let G := κ.pointwiseMul (determinantTwist H c)
  ∀ D : LocalSplitData (projection G),
  letI := D.topology
  letI := D.isTopologicalGroup
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
  let P := fun L : Rep => L.obj.IsIrreducible ∧
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
    HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt
  ∃ L : Rep, P L ∧
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsSquareIntegrableModuloCenter μ) ∧
    IsKPCharacterLift hn κ H c D ε L.obj.representation π ∧
    ∀ M : Rep, P M → IsKPCharacterLift hn κ H c D ε M.obj.representation π → Nonempty (L ≅ M)

/-- The forward implication of the local theorem, keeping the splitting arbitrary. -/
theorem KPMetaplecticCorrespondenceStatement.unique_ellipticLift
    (hFK : KPMetaplecticCorrespondenceStatement)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (ζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing ζ ∨ H = (hilbertNormResiduePairing ζ)⁻¹)
    {r : ℕ} (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let G := κ.pointwiseMul (determinantTwist H c)
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (χ : Fˣ →* ℂˣ)
      (ωt : Subgroup.center G.Extension →* ℂˣ),
      (∀ z, ‖(ωt z : ℂ)‖ = 1) →
      (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
      (∀ z, ωt ⟨_, scalarPowerLift_mem_center G n hA z⟩ = χ z) →
      ∀ π : Representation ℂ (GeneralLinear r F) W,
      π.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar χ →
      HasUniqueKPFixedCentreEllipticLift hn κ H c ε ωt π := by
  intro κ G ε χ ωt hu hg hp π hi hsq hχ D
  obtain ⟨L, ⟨hL, hsL, hωL⟩, hl, huniq⟩ :=
    (hFK F n ζ hn hA H hH r hr c hc ψ hψ D ε χ ωt hg hp).1 W π ⟨hi, hsq, hχ⟩
  refine ⟨L, ⟨hL, hsL, hωL⟩, ?_, hl, huniq⟩
  let := D.topology
  let := D.isTopologicalGroup
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : Nontrivial L.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.Extension)
    L.obj.representation.asModule
  intro μ hμ
  exact kp_squareIntegrable_of_unitary_center hr hA L.obj hωL hu (hsL μ)

/-- Specialize the local correspondence to a square-integrable component
up to twist. The adelic compatibility equations supply both central conditions. -/
theorem IsKPCompatibleCentralCharacter.exists_ellipticLift
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hFK : KPMetaplecticCorrespondenceStatement)
    (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hω : S.HasCentralCharacter ω)
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hi : τ.IsIrreducible) (hsq : JacquetLanglands.IsEssentiallySquareIntegrable τ)
    (he : Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fᵥ x) :
    HasUniqueKPFixedCentreEllipticLift (n := n) (F := Fᵥ) (r := r' + 1)
      (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c εᵥ (Ωᵥ Ω) τ := by
  obtain ⟨χ, hχ⟩ := JacquetLanglands.exists_hasScalarCharacter_generalLinear τ hsq.isAdmissible hi
  have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact hFK.unique_ellipticLift (F := Fᵥ) (n := n) (r := r' + 1)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v) Hᵥ (Or.inr rfl)
    (Nat.succ_pos _) c (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) εᵥ χ (Ωᵥ Ω)
    (fun z => h.2.2.1 ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center hζ c hc ρ hJ s hs v z⟩)
    (h.finite_coefficient hζ c hc ρ hJ s hs v hε)
    (fun z => (h.finite_power hζ c hc ρ hJ s hs v z
      (scalarPowerLift_mem_center σᵥ n (kpFinitePlace_rootsOfUnity_pow v) z)).trans
      (ht.scalar_eq_place v hω hχ he heK z).symm)
    τ hi hsq hχ

/-- Retain the three given ordinary component conditions, including
supercuspidality at index zero, when adjoining the local targets. -/
theorem IsKPCompatibleCentralCharacter.three_ellipticLifts
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hFK : KPMetaplecticCorrespondenceStatement)
    (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hω : S.HasCentralCharacter ω)
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w).symm)
    (heK : ∀ w (x : K), e w (algebraMap K (FiniteCompletion K w) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K w).Completion x)
    (u : Fin 3 → HeightOneSpectrum (𝓞 K))
    (hπ : ∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K (u i)).Completion) W),
      IsCuspidalRealizationLocalComponent S (u i)
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
        τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
        (i = 0 → GeneralLinear.IsSupercuspidal τ)) :
    ∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K (u i)).Completion) W),
      IsCuspidalRealizationLocalComponent S (u i)
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
        τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
        (i = 0 → GeneralLinear.IsSupercuspidal τ) ∧
        HasUniqueKPFixedCentreEllipticLift (n := n) (kpFinitePlace_natCast_ne_zero (u i))
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (u i) 0 hc ρ)
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ (u i)) c
          (kpFinitePlaceCoefficientCharacter hζ (u i) ε hε)
          (kpFixedCentreRestriction hζ c hc ρ hJ s hs (u i) Ω) τ := by
  intro i
  obtain ⟨W, hW, mW, τ, ht, hi, hsq, hsc⟩ := hπ i
  exact ⟨W, hW, mW, τ, ht, hi, hsq, hsc, h.exists_ellipticLift hζ c hc ρ hJ s hs (u i) hε
    hFK hcoeff hω ht hi hsq (he _) (heK _)⟩

end Langlands.KazhdanPatterson
