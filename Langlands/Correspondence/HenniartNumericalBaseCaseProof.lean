import Langlands.Correspondence.HenniartNumericalBaseCaseStatement
import Langlands.Correspondence.HenniartLaumonDeligneWeilCountProof
import Langlands.Correspondence.HenniartRefinedStrataProof

namespace Langlands.Henniart

universe uK uW uV

/-- The refined Weil and supercuspidal counts agree below the ramification index
under (I1), (LD), and the numerical injection hypothesis. -/
theorem numericalBaseCase : NumericalBaseCaseStatement.{uK, uW, uV} := by
  intro hI1 hLD p _ K N hInjections x hx k s f hRank hSlope
  have hRankPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hClose : s < (k + 1) * K.canonicalTopologicalData.ramificationIndex := by
    have hReal : (s : ℝ) < ((k + 1 : ℕ) : ℝ) *
        (K.canonicalTopologicalData.ramificationIndex : ℝ) :=
      hSlope.trans_lt (mul_lt_mul_of_pos_left hx hRankPos)
    exact_mod_cast hReal
  obtain ⟨φ, hφ⟩ := hInjections k hRank
  have hLower := (refinedStrata.{uK, uW, uV}.1 p K k φ hφ).2.2 s f
  have hWeil := laumonDeligneWeilCount.{uK, uW} hLD p K k s f hClose
  have hUpper := hI1 p K k s f
  exact ⟨le_antisymm hLower (hUpper.trans_eq hWeil.symm),
    Set.finite_of_encard_le_coe hUpper⟩

end Langlands.Henniart
