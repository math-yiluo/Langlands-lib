import Langlands.Covering.KazhdanPatterson.KPTraceChamber

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory KPTraceCoverData Langlands.QuotientIntegration Langlands.Global
attribute [local instance] trivialCoefficientAction

open Langlands.Covering.CentralCover Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
set_option backward.isDefEq.respectTransparency false

/-- In rank two a chamber can be fixed so that each cofinite central ideal
admits a common square-integrable bound on the selected constant terms. -/
def KPChamberIdealBoundStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ) (C : KPTraceCoverData hζ 2 c),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Q := KPAutomorphicQuotient C.datum C.rationalLift
  let q := LeftCosetSpace.mk (kpAutomorphicSubgroup C.datum C.rationalLift)
  let G := kpLinearScheme K 2
  let hs := (isConnectedReductive_generalLinear K (Fin 2)).smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth K G hs
  ∃ H : C.TraceChamber, ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    [IsFiniteMeasure ν] (I : Ideal (AdelicEnvelopingCenter K G hs)),
    Module.Finite ℂ (AdelicEnvelopingCenter K G hs ⧸ I.restrictScalars ℂ) →
    ∃ g : Q → ℝ, Continuous g ∧ Integrable (fun x => g x ^ 2) ν ∧ (∀ x, 1 ≤ g x) ∧
      ∀ f : Q → ℂ, MemLp f 2 ν → (∃ N : ℕ, C.TraceSmooth N f) →
        ∀ hf : IsSmoothFunction (kpCoverProjection C.datum) (f ∘ q),
        (∀ z ∈ I, coverEnvelopingValue hc hf z.val = 0) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖H.mainTerm f x‖ ≤ B * g x

end Langlands.KazhdanPatterson
