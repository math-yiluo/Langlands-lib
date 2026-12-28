import Langlands.Stabilization.Geometric.SimultaneousHeckeTrace
import Langlands.Stabilization.Geometric.UnipotentIdentityComparison
import Langlands.Stabilization.Geometric.CoefficientInductionProof
import Langlands.Stabilization.Geometric.TransferRowsProof
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.UnipotentInductionProof
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.UnipotentLabelEquivalenceProof
import Langlands.Stabilization.Geometric.UnipotentClassProof
import Langlands.Stabilization.Geometric.UnipotentCentralProjectionProof
import Langlands.Stabilization.Geometric.UnipotentIntegralProjectionProof
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinatesProof

/-! # Geometric comparison for the solutions of one coefficient recursion -/

noncomputable section

open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w r s z

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace RawFamilies

open IdentityFamily

variable (P : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

/-- At the archimedean set require intervals only eventually and only
when the added place is integral for the case and its Levi data. -/
structure ArchimedeanIntervals where
  toral : ∀ {B a}, X.AtIdentity (archSet F) B a → ∀ e, (B.C.proper.aux e).ToralImages
  original : ∀ {B a}, X.AtIdentity (archSet F) B a → P.Original hl B
  levels : ∀ {B} (hb : B ∈ X.cases), B.V = archSet F → B.G.LevelProduct (P.K hb)
  finite : ∀ {B a} (b : X.AtIdentity (archSet F) B a) i,
    ((original b).L.L.levi i).M.G.FiniteLocalUnipotent
  intervals : ∀ {B a} (b : X.AtIdentity (archSet F) B a), ∀ᶠ q : FinitePlace F in cofinite,
    P.IntegralAt b.member (insert (Sum.inr q) (archSet F)) →
    (∀ i, P.IntegralAt ((original b).L.member i) (insert (Sum.inr q) (archSet F))) →
    Nonempty (P.IdentityInterval hl unipotentFactorization hr b.member (original b)
      (insert (Sum.inr q) (archSet F)))

variable {P hl hr}

/-- Choose witnesses at every usable place, with a separate domain for each case. -/
def ArchimedeanIntervals.family (I : P.ArchimedeanIntervals hl hr) (M : X.HeckeRealization) :
    P.IdentityFamily hl unipotentFactorization hr (archSet F) where
  hecke := M
  toral := I.toral
  original := I.original
  levels := I.levels
  finite := I.finite
  allowed b q :=
    P.IntegralAt b.member (insert (Sum.inr q) (archSet F)) →
    (∀ i, P.IntegralAt ((I.original b).L.member i) (insert (Sum.inr q) (archSet F))) →
    Nonempty (P.IdentityInterval hl unipotentFactorization hr b.member (I.original b)
      (insert (Sum.inr q) (archSet F)))
  almost := I.intervals
  interval _ _ h h₁ h₂ := (h h₁ h₂).some

variable (H : ∀ {A}, A ∈ X.cases → A.HeckeInputs)
    (R : ∀ {A} (ha : A ∈ X.cases), (∃ q : FinitePlace F, Sum.inr q ∈ A.V) →
      FiniteTraceInputs.{u,v,w,r,s,z} X A (H ha))
    (hc : ConjugacyMeasureStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})

include H R hc hm hint

/-- The trace witnesses in the sources are proofs. Changing the realization
preserves the source geometry and its column and extension classes. -/
theorem IdentityFamily.HasClasses.simultaneous_of_traces
    {D : P.IdentityFamily hl unipotentFactorization hr (archSet F)}
    (U : D.HasClasses unipotentInduction) (hs : C.Inputs)
    (b : ∀ i, C.Lower i) (hsol : C.IsSolution b) (i : ↥C.settings) :
    (C.families i (b i)).UnipotentComparison ∧ (C.families i (b i)).EllipticComparison := by
  let E := {D with hecke := X.heckeRealization H R}
  have hE : E.HasClasses unipotentInduction := U
  apply hE.simultaneous coefficientRecursion transferRows hc unipotentBounded hm
    unipotentLabelEquivalence unipotentClass unipotentCentralProjection unipotentIntegralProjection
    hint unipotentMeasureCoordinates coefficientRange unipotentVanishing heckeCoefficientComparison
    unipotentReturn unipotentTestReturn leviRearrangement unramifiedLeviSingle
    regularOrbitTranslation coefficientInduction hs _ b hsol i
  intro A ha _
  exact X.heckeRealization_descent H R ha

/-- Existence and uniqueness of a simultaneous solution, with the two
comparisons for every setting of every solution, at its original level. -/
theorem ArchimedeanIntervals.simultaneous (I : P.ArchimedeanIntervals hl hr)
    (U : (I.family (X.heckeRealization H R)).HasClasses unipotentInduction) (hs : C.Inputs) :
    (∃! b, C.IsSolution b) ∧ ∀ b, C.IsSolution b → ∀ i : ↥C.settings,
      (C.families i (b i)).UnipotentComparison ∧ (C.families i (b i)).EllipticComparison :=
  ⟨((coefficientInduction C).2 hs).1,U.simultaneous_of_traces H R hc hm hint hs⟩

end RawFamilies
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
