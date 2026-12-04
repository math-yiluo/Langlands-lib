import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergLifting

/-! # Steinberg's universality theorem for pinned groups in rank at least two

Steinberg, *Lectures on Chevalley Groups*, Chapter 7, Theorem 10: over a field with more than
four elements, the Steinberg group of an indecomposable root system of rank at least two is a
universal central extension of the rational points of the split simply connected group. -/

universe w u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  HigherRankSteinberg

set_option backward.isDefEq.respectTransparency false in
/-- The pinned Steinberg projection of rank at least two is a universal central extension. -/
theorem pinnedHigherRankSteinbergUniversal :
    PinnedHigherRankSteinbergUniversalStatement.{w, u} := by
  classical
  intro k _ G _ p hsc hconn hr hsize D M
  let _ : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  let _ : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let _ : p.rootDatum.IsReduced := p.isReduced
  let _ : Nontrivial p.base.support := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  have hbij := pinnedHigherRankSteinbergPresentation k G p hsc hconn hr M
  let e := MulEquiv.ofBijective (pinnedTorusDefectProjection p M .atLeastTwo) hbij
  have hproj : pinnedSteinbergProjection p M .atLeastTwo = e.toMonoidHom.comp (toQuot D) :=
    (pinnedTorusDefectProjection_comp p M .atLeastTwo).symm
  have : Group.IsPerfect (StGroup D k) := isPerfect D M hconn hsize
  have hcent : IsCentralExtension (toQuot (k := k) D) :=
    ⟨SteinbergGroup.toTorusDefectQuotient_surjective (F := k) _, ker_toQuot_le_center D M hconn⟩
  rw [hproj]
  refine IsUniversalCentralExtension.of_exists_lift (hcent.postcomp e) ?_
  intro H _ q hq
  obtain ⟨f, hf⟩ := exists_hom_comp_eq_toQuot M hconn (hq.postcomp e.symm) hsize
  refine ⟨f, ?_⟩
  rw [← hf]
  ext g
  simp

end Langlands.Covering.BrylinskiDeligne
