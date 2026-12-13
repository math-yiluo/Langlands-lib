import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues

/-! # The finite-place global lift in a prescribed central character

Flicker and Kazhdan, *Metaplectic correspondence*, pp. 53–54, §18 and §28.
The ordinary character is compared with the given genuine central character
on the normalized local sections at scalar powers, including at infinity.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Characters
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

/-- The adelic element obtained by inserting the normalized local section at
`aⁿ I`. At finite places this uses exactly the twisted cocycle of the local
character identity, and at infinity the normalized Bruhat coordinates. -/
def kpScalarPowerAtPlace :
    ∀ v : KTheory.NumberFieldPlace K, (placeCompletion K v)ˣ → (D₀).cocycle.Extension
  | .inl v, a => kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
      (scalarPowerLift (kpFinitePlaceTwistedCocycle hζ v c hc ρ) n a)
  | .inr v, a => (D₀).localEmbedding (.inr v)
      ((WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs (.inr v)).symm
        (scalarPowerLift (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inr v)) n a))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]

/-- Character compatibility in the fixed-centre comparison. The first character
is an idele class character and the second is defined on the entire covered centre.
The local section requirements include centrality of each element being evaluated. -/
def IsKPCompatibleCentralCharacter
    (σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension) (ε : rootsOfUnity n K →* ℂˣ)
    (ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ) : Prop :=
  letI := (D₀).adelicTopology
  (∀ a, ‖(ω a : ℂ)‖ = 1) ∧
  Continuous Ω ∧ (∀ z, ‖(Ω z : ℂ)‖ = 1) ∧
  (∀ a, Ω ⟨inl (D₀).cocycle a, (D₀).cocycle.inl_mem_center a⟩ = ε a) ∧
  (∀ z : Subgroup.center (D₀).cocycle.Extension, z.val ∈ kpAutomorphicSubgroup D₀ σ → Ω z = 1) ∧
  ∀ (v : KTheory.NumberFieldPlace K) (a : (placeCompletion K v)ˣ),
    ∃ hz : kpScalarPowerAtPlace hζ c hc ρ hJ s hs v a ∈ Subgroup.center (D₀).cocycle.Extension,
      Ω ⟨_, hz⟩ = centralIdeleCharacter K ω (kpPlaceIdeleInclusion v a)

end Characters

section Action

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- Right translation by the whole covered centre acts on `V` through `Ω`. -/
def HasKPCentralAction (ν : Measure (KPAutomorphicQuotient D σ))
    (hν : IsKPQuotientRightInvariant D σ ν) (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ)
    (V : Submodule ℂ (Lp ℂ 2 ν)) : Prop :=
  ∀ z : Subgroup.center D.cocycle.Extension, ∀ x ∈ V,
    kpL2RightAction ν hν z.val x = (Ω z : ℂ) • x

end Action

/-- Flicker–Kazhdan §28 at finite places with the full genuine central character
fixed in both existence and uniqueness. The lift and the competitors have the
same central action. The local lifting relation is `IsKPCharacterLift`. -/
def KPFixedCentreGlobalLiftStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∀ u : Fin 3 → HeightOneSpectrum (𝓞 K), Function.Injective u →
    (∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K (u i)).Completion) W),
      IsCuspidalRealizationLocalComponent S (u i)
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
        τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
        (i = 0 → GeneralLinear.IsSupercuspidal τ)) →
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  ∀ (ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ),
    S.HasCentralCharacter ω → IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω →
  ∃ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V ∧
    HasKPCentralAction ν hν Ω V ∧
    (∀ v, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V) ∧
    ∀ V' : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V' →
      HasKPCentralAction ν hν Ω V' →
      (∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V') →
      IsKPFinitePlaceEllipticComponent hζ (u 0) c hc ρ hJ s hs ε hε ν hν V' →
      IsKPFinitePlaceEllipticComponent hζ (u 1) c hc ρ hJ s hs ε hε ν hν V' →
      V' = V

end Langlands.KazhdanPatterson
