import Langlands.Endoscopy.Classification.OrderedMatching

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open SimultaneousTransfer
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b z

theorem orderedMatching : OrderedMatchingStatement.{u,v,w,i,g,r,o,a,b,z} := by
  intro ho hm F _ _ _ _ _ W _ _ K B D x s Y
  constructor
  · intro X V m C f hf t
    exact (C.embedding f hf t).trans
      ((ho C.classes (C.onSource f hf) (C.onTarget t)).2.2 hm).symm
  · intro h p z h₀ hh
    obtain ⟨X, V, m, C, hs, ht, ⟨sol⟩⟩ := h p z
    obtain ⟨u, hu⟩ := hs h₀ hh
    have eqv := (hm X.G V.H V.J X.α V.θ V.φ m.N X.D V.E V.S m.A m.measures).2.2
      X.d V.s (fun δ => NormData.consistent (m.reps δ))
    obtain ⟨v, hv⟩ := eqv.2.2.mpr sol.existsMatches u
    obtain ⟨k, hk⟩ := ht v
    exact ⟨k, (ho C hu hk).2.1 hv⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers
