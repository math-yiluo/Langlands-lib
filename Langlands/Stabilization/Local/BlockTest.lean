import Langlands.Stabilization.Local.PadicTest
import Langlands.Stabilization.Local.TwistedExceptional
import Langlands.Endoscopy.SimultaneousTransfer.RegularBlock

/-! # Tests isolating a regular transfer block in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.BlockTest

open GroupScheme Endoscopy.SimultaneousTransfer Weighted HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : SourceSpace F} {Z : LocalFamily.{0,w} F}

/-- Other rows to be suppressed by shrinking the support in the ambient
group. Rational conjugacy in the ambient group is the relevant obstruction. -/
def DisjointRows (L : SourceLevi G Z.X) (B : Z.RegularBlock) (C : Finset Z.RowIndex) : Prop :=
  ∀ j ∈ C, ∀ r ∈ (Z.representatives j).reps, r ∈ L.L.regular ∧
    ∀ i ∈ (Z.representatives B.base).reps, ∀ g,
      (rationalTwist G.α).conj g (L.L.chart.j r.val) ≠ L.L.chart.j i.val

def eval (x : Z.X.tests.Q) (j : Z.RowIndex) : ℂ :=
  auxiliaryValue (Z.main j.1) j.2 x

/-- On a regular block there are no equations left on the prescribed
values. The support need only contain one point per rational class,
using the consistent transversal. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    (t : LocalTriplet G) (Z : LocalFamily.{0,w} F) (L : SourceLevi G Z.X)
    (B : Z.RegularBlock) (m : L.L.regular), m.val.val ∈ Z.fiber B.base →
    ∀ C : Finset Z.RowIndex, DisjointRows L B C →
    ∀ (laws : DescentLaws.{0}) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [ZeroDimensionalSpace Y] (Q : OrbitParameter G.α Y)
    (U : Set (rationalPoints G.G)), IsOpen U →
    (∀ i ∈ (Z.representatives B.base).reps, L.L.chart.j i.val ∈ U) →
    (∀ x ∈ U, Q.value x ∉ Twisted.exceptional t Q.value) →
    ∀ b : ↥B.chosen → ℂ, ∃ f : SchwartzBruhat (rationalPoints G.G),
      Function.support f ⊆ U ∧ G.tests.classOf f ∈ Twisted.tests t Q.value ∧
      (∀ j : ↥B.chosen, eval (Z := Z) (L.constant laws (G.tests.classOf f)) j.val = b j) ∧
      (∀ j ∈ C, eval (Z := Z) (L.constant laws (G.tests.classOf f)) j = 0) ∧
      ∀ {N : SourceSpace F} (D : SourceLevi G N),
        (∀ i : D.L.regular, ∀ g, (rationalTwist G.α).conj g (D.L.ambient i).val ∉ U) →
        D.constant laws (G.tests.classOf f) = 0

end Langlands.Stabilization.Local.BlockTest
