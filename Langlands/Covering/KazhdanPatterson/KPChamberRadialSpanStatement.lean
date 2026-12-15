import Langlands.Covering.KazhdanPatterson.KPTraceChamber

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory KPTraceCoverData Langlands.QuotientIntegration Langlands.Global
attribute [local instance] trivialCoefficientAction

/-- A compact right factor leaving a finite-dimensional span of selected
constant terms suffices for a common majorant on the quotient. -/
def KPChamberRadialSpanStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ) (C : KPTraceCoverData hζ (r+1) c),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let E := C.datum.cocycle.Extension
  let Q := KPAutomorphicQuotient C.datum C.rationalLift
  let Δ := kpAutomorphicSubgroup C.datum C.rationalLift
  ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    [IsFiniteMeasure ν] (H : C.TraceChamber) (I : Type) (f : I → Q → ℂ)
    (t : Q → E) (S : Set E), IsCompact S → (∀ x, t x ∈ S) →
    (∀ i, MemLp (f i) 2 ν ∧ ∃ N : ℕ, C.TraceSmooth N (f i)) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun p : I × E => fun x =>
      H.mainTerm (f p.1 ∘ LeftCosetSpace.rightTranslate Δ ((t x)⁻¹ * p.2)) x))) →
    ∃ g : Q → ℝ, Continuous g ∧ Integrable (fun x => g x ^ 2) ν ∧ (∀ x, 1 ≤ g x) ∧
      ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖H.mainTerm (f i) x‖ ≤ B * g x

end Langlands.KazhdanPatterson
