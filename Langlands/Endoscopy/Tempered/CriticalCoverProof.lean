import Langlands.Endoscopy.Tempered.CriticalCoverStatement
import Langlands.Stabilization.Global.HeckeDeterminantProof

/-! # Covering the critical class by the sites of a single character -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Tempered
universe u i w v

theorem criticalCover : CriticalCoverStatement.{u,i,w,v} := by
  intro F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ Ω _ χ e det reads
  let S : Set J.simple := {j | χ.character j = χ.character e}
  have inj : Set.InjOn χ.target S :=
    fun j hj k hk h => χ.distinguish j k (hj.trans hk.symm) h
  have fin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  let U := fin.toFinset
  have mem : ∀ j, j ∈ U ↔ χ.character j = χ.character e := fun _ => fin.mem_toFinset
  have bound : U.card ≤ 2 := by
    have h : U.card ≤ (Finset.univ : Finset Bool).card :=
      Finset.card_le_card_of_injOn χ.target
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (fun j hj k hk h => inj ((mem j).mp hj) ((mem k).mp hk) h)
    simpa using h
  have excluded : ∀ j, j ∉ U → J.Excluded φ j := by
    intro j hj
    rcases reads with all | ⟨D, η, read, hφ, rφ, rD⟩
    · exact (hj ((mem j).mpr (all j))).elim
    apply ((heckeDeterminant J φ).1 D η hφ).1 j
    intro h
    exact hj ((mem j).mpr ((rD j).symm.trans ((congrArg read h).trans (rφ.trans det))))
  refine ⟨U, mem, (mem e).mpr rfl, bound, excluded, fun t j hj => (excluded j hj).empty t, ?_⟩
  intro b d hbd hb hd
  have ne : b ≠ d := fun h => hbd (congrArg Subtype.val h)
  have sub : ({b, d} : Finset J.simple) ⊆ U := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(mem b).mpr hb, (mem d).mpr hd⟩
  exact (Finset.eq_of_subset_of_card_le sub (by simpa [ne] using bound)).symm

end Langlands.Endoscopy.Tempered
