import Langlands.Endoscopy.CoTempered.OrderedPositions
import Langlands.Endoscopy.Classification.GenericRealization

/-! # Opposite positions from Levi images and projection kernels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification OrderedPositions
universe g

namespace OrderedGeometryPair
variable {G H L : Type g} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]

/-- Match the embedded Levi and radical, using only the packet model. -/
def Matches (A : ParabolicModel H L) (e : G ≃ₜ* H) (z : H) (M U : Subgroup G) : Prop :=
  (∀ x : G, x ∈ M ↔ ∃ l : L, (A.lift l : H) = z * e x * z⁻¹) ∧
  (∀ x : G, x ∈ U ↔ ∃ p : A.P, A.project p = 1 ∧ (p : H) = z * e x * z⁻¹)

end OrderedGeometryPair

open OrderedGeometryPair
set_option maxHeartbeats 2200000 in
/-- Two group matches give both normalized charts with specified translates.
The pointwise Levi equations specify the induced coordinate changes. -/
def OrderedGeometryPairStatement : Prop :=
  ∀ {F G H L N : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    [Group L] [TopologicalSpace L] [Group N] [TopologicalSpace N]
    {E : RationalRealization F G} (P : E.OppositeParabolicData) (e : G ≃ₜ* H)
    (A : ParabolicModel H N) (B : ParabolicModel G L) (a : H) (b : G),
    Nonempty A.GenericModel → Nonempty B.GenericModel →
    Matches A e a P.M P.U → Matches B (ContinuousMulEquiv.refl G) b P.M P.oppositeU →
    ∃ D : Position E e A B, D.P = P ∧ D.source.k = a ∧ D.target.k = b ∧
      ∀ x : D.P.M, (A.lift (D.k (D.m x)) : H) = a * e x * a⁻¹ ∧
        (B.lift (D.m x) : G) = b * x * b⁻¹

end Langlands.Endoscopy.CoTempered
