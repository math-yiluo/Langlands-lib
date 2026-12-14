import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonexceptional
import Langlands.Automorphic.CuspidalSpectralPresentation

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField


/-- The two inducing characters are determined by the prescribed uniformizer values. -/
def KPHasUnramifiedPair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : Fin 2 → Fˣ →* ℂˣ) (z : Fin 2 → ℂˣ) : Prop :=
  ∀ i (a : Fˣ), χ i a = z i ^ (LocalFieldData.ofInstances F).ord (a : F)

/-- Outside a finite set the ordinary component is the full nonexceptional
principal series for either ordering of its two spherical parameters. -/
def KPRankTwoOrdinaryParametersStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (S : CuspidalOperatorRealization K 1) (t : SpectralSystem (Global.FinitePlace K) 2),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t →
  ∀ (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
    ∀ᶠ v in cofinite, ∀ (hv : v ∉ t.exceptional) (z : Fin 2 → ℂˣ)
      (χ : Fin 2 → (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ),
      KPHasUnramifiedPair χ z → (Eigenvalues.ofTuple z).eulerPolynomial = t.eulerPolynomial v hv →
      IsRankTwoNonexceptional χ ∧ IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp (rankTwoLinearPrincipal χ) (Matrix.GeneralLinearGroup.map (e v).toRingHom))

end Langlands.KazhdanPatterson
