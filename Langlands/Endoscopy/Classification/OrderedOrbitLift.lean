import Langlands.Endoscopy.Classification.OrderedOrbitPresentation
import Langlands.Endoscopy.Classification.OrderedRestriction
import Langlands.Endoscopy.Classification.SwapPrincipal

/-! # A measured lift at a common regular representative -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open PrincipalCuts
open scoped NNReal
universe g

/-- Conjugacy by the algebraic identity component in the given local group. -/
def ConjugateIn (G : LocalGroup.{g}) (x y : G.X) : Prop :=
  ∃ b : G.identity.toSubgroup, b.val⁻¹ * x * b.val = y

/-- The centralizer test only on elements of the identity component. -/
def Cut.CentralizerTest {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (x : C.M) : Prop :=
  ∀ b : H.toSubgroup, b.val ∈ L.identity → b⁻¹ * x.val * b = x.val → b ∈ C.M

/-- Comparison of independently measured representatives and existence of a lift
at the given Levi point, retaining the volume convention on each centralizer. -/
def OrbitLiftStatement : Prop :=
  (∀ {G : LocalGroup.{g}} (A B : Orbit G 1), UnitCore A → UnitCore B →
    A.discriminant = B.discriminant → ConjugateIn G A.point B.point →
    A.Corresponds (θ := 1) (τ := 1) (ContinuousMulEquiv.refl G.X) (fun _ => rfl) B ∧
    SameOrbit A B) ∧
  ∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (x : Orbit C.leviGroup 1) (Y : Orbit (L.acted H) 1),
    UnitCore x → UnitCore Y →
    (H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ x.point.val.val ∉ L.identity)) →
    C.CentralizerTest x.point → ConjugateIn (L.acted H) x.point.val Y.point →
    ∀ a : ℝ≥0, C.chart.Jacobian x.point a →
    (Y.discriminant : ℂ) = (x.discriminant : ℂ) * C.chart.root x.point * a →
    ∃ X : Orbit (L.acted H) 1, C.descent.Extends x X ∧ UnitCore X ∧
      X.discriminant = Y.discriminant ∧ SameOrbit X Y

end Langlands.Endoscopy.Classification.LocalGroup
