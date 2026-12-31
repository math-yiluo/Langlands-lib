import Langlands.Stabilization.Descent.CentralizerDescent

/-! # Stability and independence of descent on stable germs -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters

open Endoscopy.Weighted.OrbitalGerm

universe u

theorem centralizerDescent : CentralizerDescentStatement.{u} := by
  intro F _ _ V S P i x D R
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    have hzero : (S.input i.val).stable.classOf f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf
    change D.auxiliary R f = 0
    unfold CentralizerData.auxiliary
    split
    · change D.model.factor • D.stableUnipotent (D.descent ((S.input i.val).stable.classOf f)) = 0
      rw [hzero, map_zero, map_zero, smul_zero]
    · rfl
  · intro h
    unfold CentralizerData.auxiliary
    split
    · rename_i he
      exact (h.elim (· he.1) (· he.2)).elim
    · rfl
  · intro h L hL
    apply LinearMap.ext
    intro f
    let g := (S.input i.val).stable.classOf f
    have hg : L g - D.descent g ∈ vanishing D.group.stable D.rows.near := by
      change ∀ᶠ j in D.rows.near, D.group.stable.eval j (L g - D.descent g) = 0
      filter_upwards [hL g, D.matching g] with j hj hj'
      rw [map_sub, hj, hj', sub_self]
    have he := (Submodule.mem_dualAnnihilator D.stableUnipotent).mp h _ hg
    rw [map_sub, sub_eq_zero] at he
    exact congrArg (D.model.factor • ·) he

end Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters
