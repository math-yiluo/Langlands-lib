import Langlands.Endoscopy.Classification.LeviExpansion

namespace Langlands.Endoscopy.Classification.PacketTable
open LocalGroup
open scoped Classical

theorem componentExpansion : ComponentExpansionStatement := by
  intro character W _ _ K B M J e x s P _ C h v f hf
  subst J
  induction v using Finsupp.induction_linear with
  | zero => simp [Cuts.expansion]
  | add v w hv hw =>
    rw [map_add, Pi.add_apply, hv, hw]
    simp only [Cuts.expansion, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  | single π c =>
    rw [Duality.realize_single]
    change c * (if B.C.kind (B.P x).group = .evenO ∧ s ∉ (B.P x).family.plus then
      (M (B.P x).group).outer π f else (M (B.P x).group).inner π f) = _
    rw [h π f hf]
    simp only [Cuts.alternating, Cuts.expansion, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [character _ _ (C.admissible p π)]
    simp only [Cuts.levi, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
    ring

end Langlands.Endoscopy.Classification.PacketTable
