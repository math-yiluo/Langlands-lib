import Langlands.Ngo.Hitchin.WeightedTwistStatement
import Langlands.Ngo.Hitchin.PointEvaluation
import Langlands.Ngo.Hitchin.JetInterpolation

/-! # Positive linear families from weighted coordinates

Ngô, §4.2.3 and Lemma 4.7.2. Use the same summands for every twist.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C : Over Y} {δ : Dilation C} {I : Type u}
  {E : I → Y.Modules} {w : I → ℕ}

/-- Choose a presentation of the twist that agrees with the original
weighted coordinates in every frame, using the tensor formula. -/
noncomputable def WeightedLinearization.presentation (L : WeightedLinearization δ E w)
    (h : WeightedTwistStatement.{u}) (D : LineBundle Y) (T : LineTwist δ D) :
    LinearStructure T.bundle (fun i => tensorObj (E i) (tensorPow D.obj (w i))) :=
  Classical.choose (h Y C δ I E w L D T)

theorem WeightedLinearization.presentation_compatible (L : WeightedLinearization δ E w)
    (h : WeightedTwistStatement.{u}) (D : LineBundle Y) (T : LineTwist δ D) :
    L.Compatible T (L.presentation h D T) :=
  Classical.choose_spec (h Y C δ I E w L D T)

/-- The tensor formula and finite étale splitting give a split presentation
of every twist, with the same ranks and weights. -/
theorem WeightedLinearization.hasSplitPresentation (L : WeightedLinearization δ E w)
    (h : WeightedTwistStatement.{u}) (hs : EtaleSplit E L.rank)
    (D : LineBundle Y) (T : LineTwist δ D) : HasSplitPresentation D T.bundle :=
  ⟨I, L.finite, E, L.rank, w, L.locallyFree, L.positive, hs, ⟨L.presentation h D T⟩⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {C₀ : Over X.left} {δ₀ : Dilation C₀} {F : I → X.left.Modules}

/-- The tensor formula identifies the family used in jet interpolation.
The twisting line bundle varies after the index type and weights are fixed. -/
theorem WeightedLinearization.isLinearCoefficientFamily (L : WeightedLinearization δ₀ F w)
    (T : ∀ D : LineBundle X.left, LineTwist δ₀ D) (h : WeightedTwistStatement.{u}) :
    IsLinearCoefficientFamily X (coefficient T) :=
  ⟨I, L.finite, F, L.rank, w, L.locallyFree, L.positive, fun D => ⟨L.presentation h D (T D)⟩⟩

/-- The chosen scalar twists are a positive linear family whenever the
untwisted dilation admits weighted coordinates and the tensor formula holds. -/
theorem HasWeightedLinearization.isLinearCoefficientFamily (L : HasWeightedLinearization δ₀)
    (h : WeightedTwistStatement.{u}) : IsLinearCoefficientFamily X (twistedBundle δ₀) := by
  obtain ⟨ι, A, v, ⟨l⟩⟩ := L
  exact l.isLinearCoefficientFamily X (scalarTwist δ₀) h

end Langlands.Ngo.Hitchin
