import Langlands.Endoscopy.Classification.AuxiliaryDualRows
import Langlands.Endoscopy.Classification.LocalOrthogonalAubert
import Langlands.Endoscopy.Classification.SwapDerivative
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # Determinant compatibility of the geometric Aubert operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Langlands.Endoscopy.Classification
open scoped Classical
universe u v w i g r o t

/-- The index-two terminal model respects the quotient twist. Matching
occurrences of blocks under the swap then suffices for the determinant
compatibilities of the auxiliary tempered source. -/
def AuxiliaryTwistStatement : Prop :=
  (∀ (L : LocalGroup.{g}) (E : L.ExtensionChart.{g,r}) (χ : L.X →* ℂˣ),
    (∀ y, (χ y : ℂ) = if y ∈ L.identity then 1 else -1) →
    ∀ π σ : L.Irr.{g,max g r},
      Nonempty ((L.model π).representation.Equiv (twist χ (L.model σ).representation)) →
      letI := E.finite
      letI := E.order
      letI := E.nonarch
      E.system.deg π = E.system.deg σ ∧
        Nonempty ((E.models.sharp π).representation.Equiv
          (twist χ (E.models.sharp σ).representation))) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (d : B.Swap x),
    d.Blocks → d.PreservesDet) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K} {x : Key K} (d : B.Swap x)
    {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (T : B.GeometricOperators.{u,v,w,i,g,r,o,t} k),
    B.ComponentTemperedSubset d.original → B.EvenAction d.original →
    (B.C.kind (B.P x).group = .evenO → Nonempty d.Blocks) →
    d.SourceAction (B.duality T.operators.models))

end Langlands.Endoscopy.Classification
