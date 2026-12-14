import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPGenuineLevelSmoothing
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {ν : letI := C.topology; Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : letI := C.topology; IsKPQuotientRightInvariant C.datum C.rationalLift ν)
  [hfin : letI := C.topology; IsFiniteMeasure ν]

local notation "G" => kpPureArchimedeanSubgroup C.datum
local notation "H" => Lp ℂ 2 ν
local notation "j" => fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

theorem finite_commute_pureArch (v : HeightOneSpectrum (𝓞 K))
    (g : (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension) (a : G) :
    Commute ((j) v g) a.val := by
  have ha := mem_localCommutant_of_eq_ofInfinite C.datum v
    (ofInfinite_kpPureArchimedeanProjection C.datum a).symm
  exact C.datum.mem_localCommutant.mp ha
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).symm
      (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ g))

/-- The action of the archimedean subgroup on the full covering Hilbert space. -/
def pureArchAction : G →* (H →L[ℂ] H) :=
  letI := C.topology
  (kpL2BoundedAction hν).comp (G).subtype

omit hfin in
theorem pureArchAction_norm (g : G) (x : H) : ‖C.pureArchAction hν g x‖ = ‖x‖ :=
  letI := C.topology
  (kpL2RightTranslate ν hν g.val).norm_map x

include hfin in
theorem continuous_pureArchAction (x : H) :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous fun g => C.pureArchAction hν g x := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  exact (continuous_kpL2RightAction_orbit hν
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) x).comp
    continuous_subtype_val

variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
  [letI := C.topology; letI := C.datum.adelicTopology; BorelSpace (kpPureArchimedeanSubgroup C.datum)]
  (μ : Measure (kpPureArchimedeanSubgroup C.datum))
  (φ : kpPureArchimedeanSubgroup C.datum → ℂ) (hφ : Integrable φ μ)

include hfin in
private theorem measurable_pureArchAction (x : H) :
    AEStronglyMeasurable (fun g => C.pureArchAction hν g x) μ := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have : SecondCountableTopology G :=
    (kpPureArchimedeanCover K n (r+1) _ C.datum C.levels C.proj).2.2.1
  exact (C.continuous_pureArchAction hν x).aestronglyMeasurable

/-- The archimedean integrated operator on the covering automorphic quotient. -/
def genuineArchKernel : H →L[ℂ] H :=
  letI := C.topology
  letI := C.datum.adelicTopology
  integratedIsometricAction μ (C.pureArchAction hν) (C.pureArchAction_norm hν)
    (C.measurable_pureArchAction hν μ) φ hφ

theorem genuineArchKernel_comm (v : HeightOneSpectrum (𝓞 K))
    (g : (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension) :
    letI := C.topology
    Commute (C.genuineArchKernel hν μ φ hφ) (kpL2BoundedAction hν ((j) v g)) := by
  let := C.topology
  let := C.datum.adelicTopology
  symm
  exact integratedIsometricAction_comm μ (C.pureArchAction hν) (C.pureArchAction_norm hν)
    (C.measurable_pureArchAction hν μ) φ hφ _
    (fun a => ((C.finite_commute_pureArch v g a).map (kpL2BoundedAction hν)).eq)

end Langlands.KazhdanPatterson.KPTraceCoverData
