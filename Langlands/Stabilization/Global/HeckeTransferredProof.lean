import Langlands.Stabilization.Global.HeckeTransferred

/-! # Twisted stabilization from the nonzero transferred pairs -/

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

namespace Langlands.Stabilization.Global

universe r u v w

/-- Realize the radius forms on the nonzero pairs, apply the twisted comparison,
and identify the resulting expansions on arbitrary displays. -/
theorem heckeTransferred : HeckeTransferredStatement.{r,u,v,w} := by
  intro hHyp hReal L E F _ _ X _ _ K ram SpecIndex T S Index D₀ D B P C M r₀ N d ε
    hε hOrb hinv hD hAdm hM hB hSize H hs hb
  obtain ⟨e, he, -⟩ := (L.chart L.levels L.unit X T K C).2
  let displays := HeckeTransferred.display C H hs
  obtain ⟨I, R, hI, hR, hLev, -⟩ := hReal E L.trace.unit L.trace.finite L.trace.regroup
    L.origin L.fixed C M r₀ e he S N d hinv hM displays hb
  obtain ⟨hA, hd, hDist, hTrace, hTrans, ⟨e', hEval⟩, hWeight, hId, hStab⟩ :=
    hHyp L P C M r₀ N d I R ε hε hOrb hinv hD hAdm (fun t _ => hR t) hM hLev hB hSize hs
  refine ⟨hA, hd, hDist, hTrace, hTrans, hWeight, I, R, e, ?_, hI, hR, hLev, hId, hStab, ?_⟩
  · intro f
    have eq : e' f = e f := Subtype.ext ((hEval f).same.trans (he f).symm)
    rw [← eq]
    exact hEval f
  · intro V U t
    exact HeckeTransferred.all_displays L E displays C M r₀ e he N hinv hM I R hI hR U t

end Langlands.Stabilization.Global
