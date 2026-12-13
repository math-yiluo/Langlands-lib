import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- A single irreducible metic representation realizes the component after transport. -/
def IsKPIrreducibleMeticLocalComponent {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {r' : ℕ}
    (n : ℕ) (S : CuspidalOperatorRealization K r')
    (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
      IsKPMeticRepresentation n τ ∧ τ.IsIrreducible

/-- Forget irreducibility of the inducing product. -/
theorem IsKPIrreducibleMeticLocalComponent.toMetic {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {r' n : ℕ} {S : CuspidalOperatorRealization K r'}
    {v : HeightOneSpectrum (𝓞 K)}
    {ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
    (h : IsKPIrreducibleMeticLocalComponent n S v ev) : IsKPMeticLocalComponent n S v ev := by
  obtain ⟨W, hW, mW, τ, hτ, hm, _⟩ := h
  exact ⟨W, hW, mW, τ, hτ, hm⟩

/-- Local existence of a genuine character lift for a cuspidal component with
an irreducible metic witness. -/
def KPIrreducibleMeticLocalComponentLiftStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (_hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    Continuous ev → Continuous ev.symm →
    (∀ x : K, ev (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ S : CuspidalOperatorRealization K r', IsKPIrreducibleMeticLocalComponent n S v ev →
  ∀ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)),
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W)
    (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
    (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt),
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
    IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c D
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) τt τ

end Langlands.KazhdanPatterson
