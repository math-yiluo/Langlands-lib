import Langlands.Stabilization.Local.WeightedPadic.OrbitFull
import Langlands.Stabilization.Local.WeightedPadic.OrbitChart

/-! # Twisted traces on nonleading compact orbits -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2000000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Every fixed nonleading compact orbit in the indicated dimension range
contributes zero or a trace induced from a strictly smaller admissible source. -/
theorem properOrbit : ProperOrbit.{u} := by
  intro F _ _ _ _ _ M L N _ hL _ C D hd x hx hn π A _ _ _ t ht
  obtain ⟨z, hz, ⟨I⟩⟩ := exists_intersection C D x
  obtain ⟨w, d, h⟩ := fixed_translators C D z (by rw [hz]; exact hx)
  have := I.hlQ'.isConnectedReductive.isAffineHom
  have hlt := smaller_of_nonleading C D z I hd w d h (by rw [hz]; exact hn)
  let P : MW.ParabolicPair L.G := ⟨L.D.reductive, I.Q', I.L', I.q', I.lQ', I.hq', I.hlQ'⟩
  obtain ⟨H, Q, hdim, hQ, ho⟩ := chart_of_stable (L := L) P (base C w)
    (normalized C D z w d h I)
  obtain ⟨E⟩ := orbit_base C D x z w d h I hz Q hQ ho
  rcases E.trace π A hL t ht with hzero | ⟨hH, htrace⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨H, Q, hdim.trans_lt hlt, hH, htrace⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
