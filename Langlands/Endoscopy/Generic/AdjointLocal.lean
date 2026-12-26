import Langlands.Topology.LocallyProfiniteProof
import Langlands.Group.GL.LocalFieldTopology

/-! # Open subgroups for locally compact matrix groups -/

namespace Langlands.Endoscopy.Generic

/-- The inclusion into the matrix space detects total disconnectedness.
Compact open subgroups then follow by van Dantzig's theorem. -/
theorem adjointLocal {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [T2Space F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι F)ˣ) [LocallyCompactSpace G] :
    NonarchimedeanGroup G ∧ TotallyDisconnectedSpace G := by
  have := LocalFieldTopology.totallyDisconnectedSpace F
  have : TotallyDisconnectedSpace (Matrix ι ι F) :=
    inferInstanceAs (TotallyDisconnectedSpace (ι → ι → F))
  have : TotallyDisconnectedSpace (Matrix ι ι F)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have ht : TotallyDisconnectedSpace G := inferInstance
  refine ⟨{ is_nonarchimedean := ?_ },ht⟩
  intro U hU
  obtain ⟨H,_,hH⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
    Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨H,hH⟩

end Langlands.Endoscopy.Generic
