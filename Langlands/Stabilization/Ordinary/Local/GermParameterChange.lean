import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Change of parameter in the filters for local germs -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A continuous closed map with finite fibres lets one compute support and
proximity using the full inverse image of each set of parameter values. -/
def GermParameterChangeStatement : Prop :=
  ∀ (A : Tests.{0,0}) (T Z : Type) [TopologicalSpace T] [TopologicalSpace Z]
    (p : A.Index → T) (d : T → Z), Continuous d → IsClosedMap d →
    (∀ c, (d ⁻¹' {c}).Finite) → ∀ C : Set Z,
    regularNear A (d ∘ p) C = regularNear A p (d ⁻¹' C) ∧
    supportedOn A (d ∘ p) C = supportedOn A p (d ⁻¹' C) ∧
    nearClasses A (d ∘ p) C = nearClasses A p (d ⁻¹' C) ∧
    ∀ U : Set Z, equisingularNear A (d ∘ p) C U = equisingularNear A p (d ⁻¹' C) (d ⁻¹' U)

end Langlands.Stabilization.Ordinary.Local
