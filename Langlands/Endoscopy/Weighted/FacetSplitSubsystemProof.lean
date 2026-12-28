import Langlands.Endoscopy.Weighted.FacetSplitSubsystem
import Langlands.Endoscopy.Weighted.FacetSubsystemCentralizer
import Langlands.Endoscopy.Weighted.FacetSubsystemDiagonalizable
import Langlands.GroupScheme.Torus.DiagonalizableBaseChange

/-! # Restricting rational split charts to normalized subsystems -/

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme

universe i x y r u

/-- A rational split chart restricts to the root set of a normalized chart
under the good characteristic and rank bounds. -/
theorem splitSubsystem : SplitSubsystemStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hC M hM
  have h := hC.closedSubsystem hp hr
  obtain ⟨Q, hQ, hfg, n, hn⟩ := M.exists_diagonalizable (M.L.subsystemRootLattice R)
  have hN : IsMultiplicativeType (Diagonalizable.groupScheme (CommRingCat.of k) Q).toGrp :=
    ⟨k, inferInstance, inferInstance, Q, hQ, hfg, ⟨Diagonalizable.baseChangeIso _ Q⟩⟩
  have he : M.geometricCharacterKernel n = M.L.subsystemRootLattice R := by
    apply AddSubgroup.ext
    intro χ
    exact (M.mem_geometricCharacterKernel n χ).trans (hn χ)
  obtain ⟨H, hH, j, hs⟩ := M.exists_subsystem_of_characterKernel h n hN he
  exact ⟨hs.chart, hs.subset, j, hs.restricts, hs.rational hM⟩

end Langlands.Endoscopy.Weighted.Facet
