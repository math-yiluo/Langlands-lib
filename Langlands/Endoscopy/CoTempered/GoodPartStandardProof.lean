import Langlands.Endoscopy.CoTempered.GoodPartStandard
import Langlands.Endoscopy.CoTempered.BadInductionProof

/-! # Multiplicities and the shift in a vertical induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StandardModules
open scoped Classical

universe g r l o

theorem goodPartStandard : GoodPartStandardStatement.{g,r,l,o} := by
  intro Λ S k d D H H₀ K K₀ A τ₀ v hv
  obtain ⟨J, ft, ⟨j⟩, c, ⟨dec⟩, rfl⟩ := hv
  let count (σ : K.Irr.{g,r}) := Finset.univ.filter (fun i => c i = σ)
  have coeff (σ : K.Irr.{g,r}) : (∑ i, Finsupp.single (c i) (1 : ℂ)) σ =
      ((count σ).card : ℂ) := by
    rw [Finsupp.finsetSum_apply]
    simp [count, Finsupp.single_apply]
  refine ⟨fun σ => ⟨_, coeff σ⟩, ⟨c j, ?_⟩, ?_⟩
  · rw [coeff, Nat.cast_ne_zero]
    exact Finset.card_ne_zero.mpr ⟨j, by simp [count]⟩
  intro γ π₀ m π hγ hπ₀ he σ hσ
  rw [coeff, Nat.cast_ne_zero, Finset.card_ne_zero] at hσ
  obtain ⟨i,hi⟩ := hσ
  have eq : c i = σ := (Finset.mem_filter.mp hi).2
  subst σ
  have hm : CentralMember A.central τ₀ (c i) :=
    ⟨dec.inc i, Function.LeftInverse.injective (g := dec.proj i) (dec.retract i)⟩
  refine ⟨hm, ?_⟩
  obtain ⟨e⟩ := he
  obtain ⟨ρ,hρ,hocc⟩ := A.tadic γ π₀ m τ₀ (c i) hγ hπ₀ hm
  rwa [← hocc.eq_of_equiv e]

end Langlands.Endoscopy.CoTempered
