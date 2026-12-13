import Langlands.Covering.KazhdanPatterson.KPFixedCentreAdjustment
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatching
import Langlands.Covering.KazhdanPatterson.KPMeticComponentComparison
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftStatement
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.JacquetLanglands.CentralCharacterCompatibility

/-! # Local targets for the fixed-centre product trace -/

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

variable (hε : Function.Injective ε)
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v ε hε

/-- Every irreducible realization of the component admits a local target
with the required full central character for any supplied splitting. -/
def HasKPFixedCentreLocalTargets (e : FiniteCompletion K v ≃+* Fᵥ)
    (S : CuspidalOperatorRealization K r') (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (GeneralLinear (r' + 1) Fᵥ) W),
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)) → τ.IsIrreducible →
    ∀ D : LocalSplitData (projection σᵥ),
    ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
      (τt : Representation ℂ (σᵥ).Extension Wt),
      IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) τt τ

/-- Identify the ordinary component returned by local existence, and
adjust the character on the cover while retaining this ordinary component. -/
theorem IsKPCompatibleCentralCharacter.localTargets
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hloc : KPIrreducibleMeticLocalComponentLiftStatement)
    (support : KPGoodRegularSupportStatement) (localChar : KPCharacterLocalIntegrabilityStatement)
    (hr : 0 < r')
    (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hω : S.HasCentralCharacter ω) (hmet : IsKPIrreducibleMeticLocalComponent n S v e)
    (he : Continuous e ∧ Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fᵥ x) :
    HasKPFixedCentreLocalTargets hζ c hc ρ hJ s hs v hε e S Ω := by
  intro W _ _ τ ht hi D
  obtain ⟨U, hU, mU, π, V, hV, mV, πt, hπ, hl⟩ :=
    hloc K n hζ r' hr c hc ρ hcoeff v ε hε e he.1 he.2 heK S hmet D
  obtain ⟨i⟩ := hπ.nonempty_equiv e ht hl.2.2.1 hi
  have hl' := hl.of_equiv_right i
  obtain ⟨χ, hχ⟩ := JacquetLanglands.exists_hasScalarCharacter_generalLinear τ
    hl'.2.2.2.choose_spec.choose hi
  have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨τt, ht'⟩ := IsKPCharacterLift.withCentre_of_support (F := Fᵥ) (n := n) (r := r' + 1)
    (kpFinitePlace_natCast_ne_zero v) Hᵥ c support localChar
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl) (Nat.succ_pos _)
    (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (kpFinitePlace_rootsOfUnity_pow v) D εᵥ (Ωᵥ Ω) χ πt τ hl' hχ
    (h.finite_coefficient hζ c hc ρ hJ s hs v hε)
    (fun z => (h.finite_power hζ c hc ρ hJ s hs v z
      (scalarPowerLift_mem_center σᵥ n (kpFinitePlace_rootsOfUnity_pow v) z)).trans
      (ht.scalar_eq_place v hω hχ he.2 heK z).symm)
  exact ⟨V, hV, mV, τt, ht'⟩

/-- Assemble the local targets on any finite set, retaining essential square
integrability of the ordinary component at the distinguished place. -/
theorem HasKPFixedCentreLocalTargets.on_finset
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (d : HeightOneSpectrum (𝓞 K))
    (hmet : ∀ w, IsKPIrreducibleMeticLocalComponent n S w (e w))
    (htargets : ∀ w, HasKPFixedCentreLocalTargets hζ c hc ρ hJ s hs w hε (e w) S Ω)
    (hd : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
      (π : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K d).Completion) U),
      IsCuspidalRealizationLocalComponent S d
        (MonoidHom.comp π (Matrix.GeneralLinearGroup.map (e d).toRingHom)) ∧
      π.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable π)
    (hD : ∀ w : HeightOneSpectrum (𝓞 K),
      ∃ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c hc ρ)),
        @IsHomeomorph _ _ _ D.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w c hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ w c hc ρ).symm))
    (T : Finset (HeightOneSpectrum (𝓞 K))) :
  let G := fun v : T => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∃ (W : T → Type) (_ : ∀ v, AddCommGroup (W v)) (_ : ∀ v, Module ℂ (W v))
    (τ : ∀ v : T, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (D : ∀ v : T, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)))
    (Wt : T → Type) (_ : ∀ v, AddCommGroup (Wt v)) (_ : ∀ v, Module ℂ (Wt v))
    (τt : ∀ v, Representation ℂ (G v) (Wt v)),
    (∀ v : T, IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
      (v.1 = d → JacquetLanglands.IsEssentiallySquareIntegrable (τ v)) ∧
      @IsHomeomorph _ _ _ (D v).topology
        ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
          (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm) ∧
      IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε)
        (kpFixedCentreRestriction hζ c hc ρ hJ s hs v.1 Ω) (τt v) (τ v)) := by
  choose W g m τ ht using fun v : T => hmet v.1
  choose D htop using fun v : T => hD v.1
  choose Wt gt mt τt hl using fun v : T =>
    htargets v.1 (W v) (τ v) (ht v).1 (ht v).2.2 (D v)
  refine ⟨W, g, m, τ, D, Wt, gt, mt, τt, fun v => ⟨(ht v).1, ?_, htop v, hl v⟩⟩
  intro hv
  subst d
  obtain ⟨U, _, _, π, hπ, hi, hsq⟩ := hd
  obtain ⟨i⟩ := hπ.nonempty_equiv (e v.1) (ht v).1 hi (ht v).2.2
  exact (JacquetLanglands.isEssentiallySquareIntegrable_iff_of_equiv i).mp hsq

end Langlands.KazhdanPatterson
