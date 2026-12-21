import Langlands.Stabilization.Geometric.CoefficientCase
import Langlands.Stabilization.Geometric.Descent.Induction

/-! # The induction hypothesis on the coefficient families of §7 -/

noncomputable section

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {X : Set (EllipticCase.{u,v,w,r} F)}

/-- Forget only the quotient presentation of the central datum. -/
def EllipticCase.toCoefficientCase (e : EllipticCase.{u,v,w,r} F) :
    CoefficientCase.{u,v,w,r} F where
  G := e.group
  Z := e.projection.globalKernel
  ζ := e.character
  V := e.S
  T := e.tests
  D := e.basis
  C := e.coefficients

/-- The §7 cases in the range of the given descent problems. -/
def coefficientCases (X : Set (EllipticCase.{u,v,w,r} F)) :
    Set (CoefficientCase.{u,v,w,r} F) := EllipticCase.toCoefficientCase '' X

/-- The induction hypothesis descends to the image, with the same restriction on groups. -/
theorem inductionHypothesis_iff : InductionHypothesis G X ↔
    ∀ B ∈ coefficientCases X, InductionStep B.G G → B.C.EllipticComparison := by
  constructor
  · rintro h _ ⟨e, he, rfl⟩ hs
    exact h e he hs
  · exact fun h e he hs => h _ ⟨e, he, rfl⟩ hs

/-- Restriction to the smaller cases of a specified coefficient problem. -/
theorem inductionHypothesis_iff_smaller (A : CoefficientCase.{u,v,w,r} F) :
    InductionHypothesis A.G X ↔
      ∀ B ∈ A.smallerCases (coefficientCases X),
        InductionStep B.G A.G → B.C.EllipticComparison := by
  rw [inductionHypothesis_iff]
  exact ⟨fun h B hB => h B hB.1, fun h B hB hs => h B ⟨hB, hs.smaller⟩ hs⟩

/-- Select a compatible smaller coefficient family for a proper endoscopic input.
The stronger condition at equal derived dimension is supplied for the auxiliary group. -/
theorem InductionHypothesis.auxiliary {A : CoefficientCase.{u,v,w,r} F}
    (h : InductionHypothesis A.G X)
    (hc : CoefficientCase.ClosedUnderAuxiliaries (coefficientCases X))
    (hA : A ∈ coefficientCases X) (e : A.C.proper.reps.Index)
    (hs : InductionStep (A.C.proper.aux e).H A.G) :
    ∃ B, A.auxiliary e B ∈ A.smallerCases (coefficientCases X) ∧
      A.Uses e B ∧ B.EllipticComparison := by
  obtain ⟨B, hB, hu⟩ := hc A hA e
  have hm : A.auxiliary e B ∈ A.smallerCases (coefficientCases X) :=
    ⟨hB, (A.C.proper.aux e).smaller⟩
  exact ⟨B, hm, hu, (inductionHypothesis_iff_smaller A).mp h _ hm hs⟩

end Langlands.Stabilization.Geometric.Descent
