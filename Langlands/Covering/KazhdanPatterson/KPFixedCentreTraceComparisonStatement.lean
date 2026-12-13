import Langlands.Covering.KazhdanPatterson.KPFixedCentreIrreducibleMeticGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPFixedCentreAuxiliaryTrace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The normalized trace comparison sufficient for the fixed-centre theorem.
The order of the last two places matters in this assertion. -/
def KPFixedCentreTraceComparisonStatement : Prop :=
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
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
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
  HasKPFixedCentreAuxiliaryTrace hζ c hc ρ hJ s hs ε hε e ν hν S Ω (u 0) (u 1) (u 2)

/-- The same comparison theorem applied to two orderings determines every
component and gives uniqueness in the prescribed sector. -/
theorem KPFixedCentreTraceComparisonStatement.globalLift
    (h : KPFixedCentreTraceComparisonStatement) : KPFixedCentreIrreducibleMeticGlobalLiftStatement := by
  intro K _ _ _ n _ hζ r' hr c hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he heK
    ν hν hne hfin S hsplit hsph hmet u hu huπ D σ ω Ω hω hΩ
  have haux := h K n hζ r' hr c hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε e he heK
    ν hν hne hfin S hsplit hsph hmet
  have hbd := haux u hu huπ ω Ω hω hΩ
  let p : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp0 : p 0 = 0 := by decide
  have hp1 : p 1 = 2 := by decide
  have hp2 : p 2 = 1 := by decide
  have hdb := haux (u ∘ p) (hu.comp p.injective) (by
    intro i
    obtain ⟨W, hW, mW, τ, ht, hi, hsq, hsc⟩ := huπ (p i)
    exact ⟨W, hW, mW, τ, ht, hi, hsq, fun hi0 => hsc (hi0 ▸ hp0)⟩) ω Ω hω hΩ
  simp only [Function.comp_apply, hp0, hp1, hp2] at hdb
  exact hbd.globalLift hdb (hu.ne (by decide))

end Langlands.KazhdanPatterson
