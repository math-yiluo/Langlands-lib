import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Stabilization.Geometric.UnramifiedModelStatement

/-! # Inertia on a simply connected member of a nonstandard triple -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Descent

open Global GroupScheme Nonstandard

/-- Existence of a reductive model of this very group after completion. -/
def DescentGeometry.HasModel {F : Type} [Field F] [NumberField F]
    (G : Pinned F) (v : FinitePlace F) : Prop :=
  letI : ValuativeRel (Geometric.AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (Geometric.AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  ∃ M : IntegralModel ↥𝒪[Geometric.AtPlace F (.inr v)] (Geometric.AtPlace F (.inr v))
      ((GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F (.inr v)))).obj G.group),
    IsReductive M.group

/-- Trivial inertia on all signed roots of the given rational torus suffices
for unramifiedness of a quasi-split simply connected group at this place. -/
def DescentPinnedInertiaStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    (b : Geometric.ClosureMap F (Geometric.AtPlace F (.inr v))) (G : Pinned F),
    IsQuasiSplit G.group → IsSimplyConnected G.group →
    (∀ σ ∈ Endoscopy.Global.inertia v, ∀ i, (G.pin.galoisAction (b.res σ)).indexEquiv i = i) →
    Unramified G v ∧ DescentGeometry.HasModel G v

end Langlands.Stabilization.Descent
