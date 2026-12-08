import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-! # Agreement of ordered inducing data described by block labels -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

set_option backward.isDefEq.respectTransparency false

/-- Two permutations are heterogeneously equal when they act on the same number of
positions and agree numerically on corresponding positions. -/
theorem finPermutation_heq_of_val {d e : ℕ} (h : d = e)
    {σ : Equiv.Perm (Fin d)} {τ : Equiv.Perm (Fin e)}
    (hf : ∀ i, (σ i).val = (τ (Fin.cast h i)).val) : HEq σ τ := by
  subst e
  exact heq_of_eq (Equiv.ext fun i => Fin.ext (hf i))

variable {F : Type} [RCLike F] {N M : ℕ} {B : BlockShape N} {B' : BlockShape M}
  {π : Blocks F B} {π' : Blocks F B'} {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}

/-- Labels witnessing equality of positions, block ranks, blocks and parameters identify
the entire inducing data, including the total ranks determined by the block ranks. -/
theorem inducingData_heq_of_labels {L : Type} (e : L ≃ Fin B.length) (e' : L ≃ Fin B'.length)
    (hpos : ∀ x, (e x).val = (e' x).val)
    (hsize : ∀ x, B.size (e x) = B'.size (e' x))
    (hblocks : ∀ x, HEq (π (e x)) (π' (e' x)))
    (hparam : ∀ x, s (e x) = s' (e' x)) : N = M ∧ HEq B B' ∧ HEq π π' ∧ HEq s s' := by
  let f := e.symm.trans e'
  have hf (i : Fin B.length) : B.size i = B'.size (f i) := by
    simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply] using hsize (e.symm i)
  have hN : N = M := B.sum_eq.symm.trans ((Fintype.sum_equiv f _ _ hf).trans B'.sum_eq)
  have hl : B.length = B'.length := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  have he (x : L) : Fin.cast hl (e x) = e' x := Fin.ext (hpos x)
  have hsize' (i : Fin B.length) : B.size i = B'.size (Fin.cast hl i) := by
    obtain ⟨x, rfl⟩ := e.surjective i
    rw [he]
    exact hsize x
  subst M
  have hB := BlockShape.ext_of_size hl hsize'
  subst B'
  have heq (x : L) : e x = e' x := he x
  refine ⟨rfl, HEq.rfl, heq_of_eq (funext fun i => ?_), heq_of_eq (funext fun i => ?_)⟩
  · obtain ⟨x, rfl⟩ := e.surjective i
    have at_same_index {i j : Fin B.length} (h : i = j) (hb : HEq (π i) (π' j)) :
        π i = π' i := by
      subst j
      exact eq_of_heq hb
    exact at_same_index (heq x) (hblocks x)
  · obtain ⟨x, rfl⟩ := e.surjective i
    simpa only [← heq x] using hparam x

end Langlands.NormalizedIntertwining.Archimedean
