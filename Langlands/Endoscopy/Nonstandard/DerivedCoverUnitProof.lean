import Langlands.Endoscopy.Nonstandard.DerivedCoverUnit
import Langlands.GroupScheme.Rational.CentralIsogenySplitRank
import Langlands.GroupScheme.Rational.SplitTorusRationalRank
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # Bounding both ranks in nonstandard transfer by the ambient absolute rank -/

namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {H C D : GroupScheme (Spec (CommRingCat.of F))}
    {A B : DiagramPinned F K}

/-- The two character ranks are bounded by the geometric split rank of the
ambient group containing the subgroup from which the first cover is formed. -/
theorem Triple.ranks_of_derivedCover [IsAffineHom H.X.hom]
    (T : Triple A B) {i : C ⟶ H} {d : D ⟶ C} {π : A.group ⟶ D}
    (hi : IsClosedSubgroup i) (hc : IsSimplyConnectedDerivedCover d π)
    {n : ℕ} (hn : splitRank ((GroupScheme.baseChange (algebraBaseMap F K)).obj H) ≤
      (n : ℕ∞)) :
    Module.finrank ℤ A.datum.X ≤ n ∧ Module.finrank ℤ B.datum.X ≤ n := by
  let b := algebraBaseMap F K
  let R := GroupScheme.baseChange b
  have := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have : IsFinite (R.map π).hom.hom.left :=
    (hc.isSimplyConnectedCover.isCentralIsogeny.isIsogeny.baseChange b).1
  have hr : splitRank (R.obj A.group) ≤ (n : ℕ∞) := calc
    _ ≤ splitRank (R.obj D) := splitRank_le_of_isFinite (R.map π)
    _ ≤ splitRank (R.obj H) := splitRank_le_of_isClosedSubgroup _
      ((hc.isDerivedSubgroup.1.comp hi).baseChange b)
    _ ≤ _ := hn
  let P := A.pin.toSplitPinning
  have hP : IsSplitSubtorus P.inclusion := ⟨P.isSplitTorus, P.isMaximalTorus.2.1⟩
  have hA := hP.splitTorusRank_le_splitRank.trans hr
  change (Module.finrank ℚ (TensorProduct ℤ ℚ A.datum.X) : ℕ∞) ≤ (n : ℕ∞) at hA
  rw [Module.finrank_baseChange] at hA
  have ha : Module.finrank ℤ A.datum.X ≤ n := by exact_mod_cast hA
  have he := T.j.pull.finrank_eq
  change Module.finrank ℚ (TensorProduct ℤ ℚ B.datum.X) =
    Module.finrank ℚ (TensorProduct ℤ ℚ A.datum.X) at he
  rw [Module.finrank_baseChange, Module.finrank_baseChange] at he
  exact ⟨ha, he.le.trans ha⟩

/-- The same residue characteristic bound works for every such pair. -/
theorem derivedCoverUnit : DerivedCoverUnitStatement := by
  intro h n
  obtain ⟨N, hN⟩ := h n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ H C D _ i d A B π T hi hc hn
  obtain ⟨ha, hb⟩ := T.ranks_of_derivedCover hi hc hn
  exact hN T ha hb

end Langlands.Endoscopy.Nonstandard
