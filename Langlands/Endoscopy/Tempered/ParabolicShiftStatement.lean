import Langlands.Endoscopy.Tempered.ArthurBranchesStatement
import Langlands.Endoscopy.Tempered.InducedRestrictionTraceStatement

/-! # Changing the lift of a normalized parabolic operator -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification GenericIntertwining CoTempered Whittaker
open scoped Classical

universe g r d b l z o

namespace InducedRestriction

/-- A regular Arthur family for the original operator and a translated
Jacquet chart for the lift corrected on the left by `m`. -/
def ShiftChart {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    [Group M] [TopologicalSpace M] {A : ParabolicModel G M} {x : A.Lift} (m : M)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    (T : ParabolicModel.Operator π x) (H : OpenSubgroup G) (U : Subgroup G) (χ : U →* ℂˣ)
    (N : Subgroup M) (ξ : N →* ℂˣ) (two : Bool) : Prop :=
  let L := functionals N ξ π
  Nontrivial L →
  ∃ Z : ParabolicModel.GenericRealization π (fun _ : Unit => x) (fun _ => T.normalized),
    ∃ (Ω : Type o) (_ : Monoid Ω) (w : Ω → Lift Z.model.D Z.model.D) (κ : Ω → ℂ)
      (B : ArthurOperatorData.{g,r,d,b,l,o} (Z.model.rep π) w κ Z.family) (a : Ω)
      (u : Lift Z.model.D Z.model.D) (n : ℕ) (σ : SignedPermutation n),
      Z.lift () = w a ∧ Z.scalar () = κ a ∧
      u.rep = (Z.model.levi m : G) * (w a).rep ∧
      ShiftedCharts.{g,r,d,b,l,z,o} B a u σ (if two then H.toSubgroup else ⊤) U χ 1 L

end InducedRestriction

/-- The same corrected lift works for all inducing classes. The unpaired
comparison is derived from regular charts only at classes admitting forms. -/
def ParabolicShiftStatement : Prop :=
  ∀ {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (A : ParabolicModel G M) (x : A.Lift) (m : M),
    (∃ k : ℕ, k ≠ 0 ∧ m ^ k = 1) →
    ∃ y : A.Lift, y.rep = (A.lift m : G) * x.rep ∧ (∀ t, y.act t = m * x.act t * m⁻¹) ∧
    ∀ {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
      (T : ParabolicModel.Operator π x),
      ∃ R : ParabolicModel.Operator π y,
        R.extension.toLinearMap = (π m).comp T.extension.toLinearMap ∧
        (∀ f g, (R.normalized f).1.1 g = π (x.act.symm m⁻¹) ((T.normalized f).1.1 g)) ∧
        R.selfMap = T.selfMap ∧
        ∀ [MeasurableSpace G] [SecondCountableTopology G] (H : OpenSubgroup G) (U : Subgroup G)
          (χ : U →* ℂˣ) (N : Subgroup M) (ξ : N →* ℂˣ) (two : Bool),
          InducedRestriction.ShiftChart.{g,r,d,b,l,z,o} m T H U χ N ξ two →
          InducedRestriction.Comparison A H U χ N ξ two π R

end Langlands.Endoscopy.Tempered
