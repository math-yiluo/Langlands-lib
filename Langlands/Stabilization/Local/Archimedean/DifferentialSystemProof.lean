import Langlands.Stabilization.Local.Archimedean.DifferentialSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

/-! # Consequences of Arthur's differential equations (MW IX.1.2)

The diagonal orbital integrals detect operators. Induction on the ambient Levi then
recovers each coefficient of an expansion in weighted orbital integrals. We apply this
comparison both to two solutions and to the two expansions for a product.
-/

open Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y

namespace DifferentialSystem

variable (S : DifferentialSystem.{u,v,w,x,y})

theorem mem_between {L K U : S.Levi} : K ∈ S.between L U ↔ L ≤ K ∧ K ≤ U := by
  simp [between]

theorem between_self (L : S.Levi) : S.between L L = {L} := by
  ext K
  rw [mem_between, Finset.mem_singleton]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Agreement on all diagonal orbital integrals determines an operator. -/
theorem eq_of_smul_integral (L : S.Levi) {A B : S.Op}
    (h : ∀ f : S.Test L, A • S.integral L L f = B • S.integral L L f) : A = B := by
  apply sub_eq_zero.mp
  apply S.detects L
  intro f
  rw [sub_smul, sub_eq_zero, h f]

/-- If two expansions agree for every ambient Levi between `L` and `U`, their
coefficients at `U` coincide. This is the induction leading to MW IX.1.2 (5). -/
theorem eq_of_sum_smul_integral (A B : S.Levi → S.Op) {L U : S.Levi} (hLU : L ≤ U)
    (h : ∀ K : S.Levi, L ≤ K → K ≤ U → ∀ f : S.Test K,
      ∑ J ∈ S.between L K, A J • S.integral J K f =
      ∑ J ∈ S.between L K, B J • S.integral J K f) : A U = B U := by
  induction U using WellFoundedLT.induction with
  | _ U ih =>
    apply S.eq_of_smul_integral U
    intro f
    have hU := h U hLU le_rfl f
    have hmem : U ∈ S.between L U := S.mem_between.mpr ⟨hLU, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hU
    have hrest : ∑ J ∈ (S.between L U).erase U, A J • S.integral J U f =
        ∑ J ∈ (S.between L U).erase U, B J • S.integral J U f := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      obtain ⟨hne, hJ⟩ := Finset.mem_erase.mp hJ
      obtain ⟨hLJ, hJU⟩ := S.mem_between.mp hJ
      rw [ih J (lt_of_le_of_ne hJU hne) hLJ (fun K hLK hKJ => h K hLK (hKJ.trans hJU))]
    rw [hrest] at hU
    exact add_right_cancel hU

end DifferentialSystem

open DifferentialSystem

/-- The equations (1) determine the operators on the ambient centre. -/
theorem equationUniqueness : EquationUniquenessStatement.{u,v,w,x,y} := by
  intro S δ δ' hδ hδ' L U hLU z hz
  refine S.eq_of_sum_smul_integral (fun J => δ' L J z) (fun J => δ L J z) hLU ?_
  intro K hLK hKU f
  let a : S.centre K := ⟨z, S.centre_anti hKU hz⟩
  exact (hδ' L K hLK a f).symm.trans (hδ L K hLK a f)

/-- The action on ordinary orbital integrals identifies the diagonal operator in (2). -/
theorem equationDiagonal : EquationDiagonalStatement.{u,v,w,x,y} := by
  intro S δ hδ L d hd z hz
  apply S.eq_of_smul_integral L
  intro f
  have heq := hδ L L le_rfl ⟨z, hz⟩ f
  rw [S.between_self, Finset.sum_singleton] at heq
  exact heq.symm.trans (hd ⟨z, hz⟩ f)

/-- The product formula (3), with multiplication in `S.Op` in composition order. -/
theorem equationProduct : EquationProductStatement.{u,v,w,x,y} := by
  intro S δ hδ L U hLU z hz z' hz'
  refine S.eq_of_sum_smul_integral (fun J => δ L J (z * z'))
    (fun J => ∑ I ∈ S.between L J, δ L I z * δ I J z') hLU ?_
  intro K hLK hKU f
  let a : S.centre K := ⟨z, S.centre_anti hKU hz⟩
  let b : S.centre K := ⟨z', S.centre_anti hKU hz'⟩
  refine (hδ L K hLK (a * b) f).symm.trans ?_
  rw [mul_smul, hδ L K hLK a]
  have hinner : ∀ I ∈ S.between L K, δ L I a • S.integral I K (b • f) =
      ∑ J ∈ S.between I K, (δ L I a * δ I J b) • S.integral J K f := by
    intro I hI
    rw [hδ I K (S.mem_between.mp hI).2 b, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ => (mul_smul _ _ _).symm
  rw [Finset.sum_congr rfl hinner]
  -- Sum over L ≤ I ≤ J ≤ K by fixing J first.
  rw [Finset.sum_comm' (t' := S.between L K) (s' := fun J => S.between L J)]
  · refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_smul]
  · intro I J
    simp only [mem_between]
    constructor
    · rintro ⟨⟨hLI, _⟩, hIJ, hJK⟩
      exact ⟨⟨hLI, hIJ⟩, hLI.trans hIJ, hJK⟩
    · rintro ⟨⟨hLI, hIJ⟩, _, hJK⟩
      exact ⟨⟨hLI, hIJ.trans hJK⟩, hIJ, hJK⟩

theorem differentialSystem : DifferentialSystemStatement.{u,v,w,x,y} :=
  ⟨equationUniqueness, equationDiagonal, equationProduct⟩

end Langlands.Stabilization.Local.Archimedean
