import Langlands.Endoscopy.MW.KLeviLift
import Langlands.Endoscopy.MW.PureFrame

/-! # Pure inner charts for the real Levi components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

namespace KLeviSpace.LiftedComparison
variable {K : KSpace} {L : KLeviSpace K} {i j : L.support} {B : L.Cover i}
  (C : L.LiftedComparison i j B) (D : L.Cover j)

/-- The projection square over the algebraic closure, on all test schemes. -/
def Lifts (s : LocalGroupIso D.component.sc B.component.sc (barSpec ℝ)) : Prop :=
  ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ D.component.sc.X),
    B.component.project (s.toFun a x) = C.e.toFun a (D.component.project x)

/-- The Galois comparison on the covers uses the same simply connected cocycle. -/
def InnerSC (s : LocalGroupIso D.component.sc B.component.sc (barSpec ℝ)) : Prop :=
  ∀ (σ : Gamma) {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ D.component.sc.X),
    s.toFun a x = MulAut.conj (a ≫ C.v.val σ) (s.toFun (a ≫ galArrow σ) x)

end KLeviSpace.LiftedComparison

/-- There is a unique lift, and its Galois conjugates are given by the Levi cocycle. -/
def KLeviChartStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (i j : L.support) (B : L.Cover i)
    (C : L.LiftedComparison i j B) (D : L.Cover j),
    (∃! s, C.Lifts D s) ∧ ∀ s, C.Lifts D s → C.InnerSC D s

end Langlands.Endoscopy.MW
