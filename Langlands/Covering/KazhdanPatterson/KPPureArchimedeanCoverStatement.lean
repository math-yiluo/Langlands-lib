import Langlands.Covering.KazhdanPatterson.KPFiniteSliceExpansion
import Langlands.Representation.RealReductive.FiniteCover

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.RealReductive
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Project the purely archimedean subgroup to the infinite matrices. -/
def kpPureArchimedeanProjection {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) :
    kpPureArchimedeanSubgroup D →* InfiniteAdelicGL K r :=
  ((AdelicGL.infinite K r).toMonoidHom.comp (kpNumberFieldAdelicProjection D)).comp
    (kpPureArchimedeanSubgroup D).subtype

/-- The archimedean subgroup with its actual adelic topology is a finite central
cover with finitely many components and inversion-invariant Haar measures. -/
def KPPureArchimedeanCoverStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    letI := D.adelicTopology
    let G := kpPureArchimedeanSubgroup D
    IsFiniteCentralCover (kpPureArchimedeanProjection D) ∧
      T2Space G ∧ SecondCountableTopology G ∧ Finite (ConnectedComponents G) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], μ.IsInvInvariant

end Langlands.KazhdanPatterson
