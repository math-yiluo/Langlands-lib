import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspWeak
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSelectingFactor

/-! # Weak lifts with additional prescribed places -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => Global.FinitePlace K
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

/-- A single discrete genuine summand satisfying weak lifting and lifting
at every member of the specified finite set. -/
def IsWeakFixedCentreLiftOn (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (Y : Finset P) (J : Submodule ℂ (Lp ℂ 2 δ)) : Prop :=
  C.IsWeakFixedCentreLift e R hδ Ω J ∧
    ∀ v ∈ Y, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property e δ hδ R J

end Langlands.KazhdanPatterson.KPTraceCoverData
