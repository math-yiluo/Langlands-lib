import Langlands.Stabilization.Local.Weighted.CoverActionStatement
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport

/-! # Lifting points whose orbit closure contains the identity -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

/-- Rational conjugation can bring a point into every neighborhood of the identity. -/
def contracting {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F) : Set (rationalPoints X.G) :=
  {x | 1 ∈ closure (Set.range fun g => g⁻¹ * x * g)}

end CentralCoverChart

open CentralCoverChart

/-- Point comparison for the unipotent restriction in MW III.3.1. -/
def CoverContractionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), (∃ U, C.Representatives U) →
    (∀ x ∈ C.upstairs, ∀ g, g⁻¹ * x * g ∈ C.upstairs) →
    (contracting S ⊆ C.upstairs) ∧
    (contracting S ⊆ {x | unipotentPoint x}) ∧
    Set.BijOn C.proj (contracting S) (contracting G) ∧
    ({y | unipotentPoint y} ⊆ contracting G →
      Set.BijOn C.proj (C.upstairs ∩ {x | unipotentPoint x}) {y | unipotentPoint y} ∧
      ∀ x ∈ C.upstairs, unipotentPoint (C.proj x) ↔ unipotentPoint x)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.contracting
#check Langlands.Stabilization.Local.Weighted.CoverContractionLaws

end Langlands.Stabilization.Local.Weighted
