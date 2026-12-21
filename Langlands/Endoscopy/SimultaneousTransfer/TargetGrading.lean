import Langlands.Endoscopy.SimultaneousTransfer.ClassChart

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LocalFamily.Grading
variable {Z : LocalFamily.{u,w} F} (A : Z.Grading)

/-- At level `n`, ignore top points meeting an irrelevant restriction or a
    relevant restriction of higher degree, up to stable and central motion. -/
def survives (n : ℕ) (e : Z.Ell) (q : Regular (Z.upper e).φ) : Prop :=
  (∀ r, (Z.other e r).avoids q) ∧ ∀ r p, Z.label (Z.pair e r) = some p →
    n < A.degree p → (Z.targetLevi e r).avoids q

/-- Common regular points of a further Levi that also embed into the top
    regular locus and are seen by a vanishing top restriction. -/
def boundary (n : ℕ) (e : Z.Ell) (r : Z.Relevant e) {V : StableSpace F}
    (W : TargetLevi (Z.Y (Z.pair e r)) V) : Set (Regular V.φ) := {q |
  ∃ (h : q ∈ W.W.up.regular)
    (k : W.W.up.ambient ⟨q, h⟩ ∈ (Z.targetLevi e r).W.up.regular),
      ¬ A.survives n e ((Z.targetLevi e r).W.up.ambient ⟨_, k⟩)}

/-- A separating set of nested evaluations on the lower stable quotient. -/
def detects (n : ℕ) (e : Z.Ell) (r : Z.Relevant e) {V : StableSpace F}
    (W : TargetLevi (Z.Y (Z.pair e r)) V) : Prop :=
  ∀ b : V.tests.Q, (∀ q ∈ A.boundary n e r W, V.tests.eval q b = 0) → b = 0

/-- A sufficient cuspidality criterion in terms of proper stable restrictions. -/
def TargetGeometry (laws : DescentLaws.{u}) : Prop :=
  ∀ e r p, Z.label (Z.pair e r) = some p → ∀ a : (Z.Y (Z.pair e r)).tests.Q,
    (∀ (V : StableSpace F) (W : TargetLevi (Z.Y (Z.pair e r)) V),
      A.detects (A.degree p) e r W → W.restrict laws a = 0) →
    a ∈ A.stableCusp (Z.pair e r)

variable (laws : DescentLaws.{u}) (low : Z.LowerExists)

theorem survives_of_ne {n : ℕ} {y : (Z.diagram laws).Extended}
    (hy : y ∈ (Z.diagram laws).simultaneous) (below : (Z.layers laws A low).targetBelow (n+1) y)
    (e : Z.Ell) (q : Regular (Z.upper e).φ) (ne : (Z.upper e).tests.eval q (y (Z.top e)) ≠ 0) :
    A.survives n e q := by
  constructor
  · intro r
    exact (Z.other e r).avoids_of_ne laws _ (hy.2.2 e r) q ne
  · intro r p hp hr
    exact (Z.targetLevi e r).avoids_of_ne laws _
      ((hy.2.1 e r).trans (below p _ hp hr)) q ne

theorem nested_zero {n : ℕ} {y : (Z.diagram laws).Extended}
    (hy : y ∈ (Z.diagram laws).simultaneous) (below : (Z.layers laws A low).targetBelow (n+1) y)
    (e : Z.Ell) (r : Z.Relevant e) {V : StableSpace F} (W : TargetLevi (Z.Y (Z.pair e r)) V)
    (h : A.detects n e r W) : W.restrict laws (y (Z.pair e r)) = 0 := by
  apply h
  rintro q ⟨hq, k, out⟩
  have ht : (Z.targetLevi e r).restrict laws (y (Z.top e)) = y (Z.pair e r) := hy.2.1 e r
  have step := W.eval laws ⟨q, hq⟩ (y (Z.pair e r))
  have top := (Z.targetLevi e r).eval laws ⟨_, k⟩ (y (Z.top e))
  apply step.trans
  apply (congrArg ((Z.Y (Z.pair e r)).tests.eval (W.W.up.ambient ⟨q, hq⟩)) ht.symm).trans
  apply top.trans
  exact not_ne_iff.mp fun ne => out (A.survives_of_ne laws low hy below e _ ne)

theorem targetLeading (geo : A.TargetGeometry laws) :
    (Z.layers laws A low).TargetLeading := by
  intro n y hy below p i
  have label : Z.label i.val = some p.val := i.property
  have leading (j : Z.Plus) (hj : Z.label j = some p.val) : y j ∈ A.stableCusp j := by
    rcases Z.covered j with ⟨e, he⟩ | ⟨e, r, hr⟩
    · exact (Option.some_ne_none _ (hj.symm.trans ((Z.top_iff j).mpr ⟨e, he⟩))).elim
    · subst j
      apply geo e r p.val hj
      intro V W h
      have deg : A.degree p.val = n := p.property.2
      exact A.nested_zero laws low hy below e r W (deg ▸ h)
  exact leading i.val label

end LocalFamily.Grading
end Langlands.Endoscopy.SimultaneousTransfer
