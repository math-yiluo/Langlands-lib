import Langlands.Endoscopy.Weighted.FacetMaxApartmentLevi
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.GroupScheme.Rational.LeviCentralizerCharacterizationProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.SplitCentralEmbedding
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer

/-! # Maximal split apartments along rational Levi inclusions -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe i x y r u

/-- A maximal split torus in the Levi chart remains maximal split in the ambient
group because its centralizer lies in the Levi. -/
theorem maxApartmentLevi : MaxApartmentLeviStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C M h j hj hlev hmax
  obtain ⟨T, haff, t, ht, hpoint⟩ := hmax
  refine ⟨T, haff, t ≫ j, ?_, ?_⟩
  · obtain ⟨Z, a, aM, -, hrep, heq, hz⟩ :=
      (leviCentralizerCharacterization F C.G C.redG M.G j).mp hlev
    let : IsAffineHom M.G.X.hom := M.redG.isAffineHom
    obtain ⟨f, hf, -, -⟩ := hz.exists_commFactor_of_isMaximalSplitTorus ht
    apply ht.comp_of_torusCentralizer_le_range hj.closed
    rw [hrep.2]
    exact torusCentralizer_le_of_factor _ _ (CommGroupScheme.groupHom f)
      (by rw [← Category.assoc, hf, heq])
  · intro s
    obtain ⟨b, hb⟩ := hpoint s
    obtain ⟨c, hc, -⟩ := hj.torus_reverse b
    exact ⟨c, by rw [Grp.comp_hom_hom, ← Category.assoc, hb, hc]⟩

end Langlands.Endoscopy.Weighted.Facet
