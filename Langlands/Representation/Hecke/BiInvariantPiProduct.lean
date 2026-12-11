import Langlands.Representation.Hecke.BiInvariantProduct

/-! # Finite tensor expansions on finite products of groups -/

noncomputable section

namespace Langlands.Hecke.TestFunction

open Langlands.HarmonicAnalysis

universe w

section Cons

variable {n : ℕ} (G : Fin (n + 1) → Type w)

/-- Splitting off the first coordinate of a finite product of spaces. -/
def finConsHomeomorph [∀ i, TopologicalSpace (G i)] :
    G 0 × (∀ i : Fin n, G i.succ) ≃ₜ ∀ i, G i where
  toEquiv := Fin.consEquiv G
  continuous_toFun := continuous_fst.finCons continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

@[simp] theorem finConsHomeomorph_apply [∀ i, TopologicalSpace (G i)]
    (x : G 0 × (∀ i : Fin n, G i.succ)) :
    finConsHomeomorph G x = Fin.cons x.1 x.2 := rfl

variable {G}

theorem cons_mul_cons [∀ i, Group (G i)] (a b : G 0) (p q : ∀ i : Fin n, G i.succ) :
    (Fin.cons (a * b) (p * q) : ∀ i, G i) = Fin.cons a p * Fin.cons b q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem cons_mem_pi [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} {a : G 0}
    {p : ∀ i : Fin n, G i.succ} (ha : a ∈ K 0) (hp : p ∈ Subgroup.pi Set.univ fun i => K i.succ) :
    (Fin.cons a p : ∀ i, G i) ∈ Subgroup.pi Set.univ K := by
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hp j (Set.mem_univ j)

theorem pullback_finConsHomeomorph_mem_biInvariant [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] {K L : ∀ i, Subgroup (G i)} {f : SchwartzBruhat (∀ i, G i)}
    (hf : f ∈ biInvariant (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ L)) :
    pullback (finConsHomeomorph G) f ∈
      biInvariant ((K 0).prod (Subgroup.pi Set.univ fun i : Fin n => K i.succ))
        ((L 0).prod (Subgroup.pi Set.univ fun i : Fin n => L i.succ)) := by
  constructor
  · intro k z
    change f (Fin.cons (k.val.1 * z.1) (k.val.2 * z.2)) = f (Fin.cons z.1 z.2)
    rw [cons_mul_cons]
    exact hf.1 ⟨_, cons_mem_pi k.property.1 k.property.2⟩ _
  · intro l z
    change f (Fin.cons (z.1 * l.val.1) (z.2 * l.val.2)) = f (Fin.cons z.1 z.2)
    rw [cons_mul_cons]
    exact hf.2 ⟨_, cons_mem_pi l.property.1 l.property.2⟩ _

end Cons

variable {n : ℕ} {G : Fin n → Type w} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, T2Space (G i)]

/-- A test function on a nonempty finite product of groups that is bi-invariant under
product subgroups is a finite sum of products of bi-invariant test functions on the
factors. -/
def BiInvariantPiTensorExpansionStatement
    {n : ℕ} {G : Fin n → Type w} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, T2Space (G i)] : Prop :=
  0 < n → ∀ {K L : ∀ i, Subgroup (G i)} (f : SchwartzBruhat (∀ i, G i)),
    f ∈ biInvariant (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ L) →
    ∃ (N : ℕ) (α : Fin N → ∀ i, biInvariant (K i) (L i)),
      ∀ x, f x = ∑ j, ∏ i, (α j i).val (x i)

private theorem succ_expansion :
    ∀ (n : ℕ) (G : Fin (n + 1) → Type w) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, T2Space (G i)] {K L : ∀ i, Subgroup (G i)} (f : SchwartzBruhat (∀ i, G i)),
      f ∈ biInvariant (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ L) →
      ∃ (N : ℕ) (α : Fin N → ∀ i, biInvariant (K i) (L i)),
        ∀ x, f x = ∑ j, ∏ i, (α j i).val (x i) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ K L f hf
    obtain ⟨N, α, β, hsum⟩ :=
      exists_biInvariant_tensor_expansion _ (pullback_finConsHomeomorph_mem_biInvariant hf)
    let γ (j : Fin N) : ∀ i, biInvariant (K i) (L i) :=
      Fin.cons ((β j).val default • α j) (fun i => i.elim0)
    refine ⟨N, γ, fun x => ?_⟩
    have hx := hsum (x 0) (Fin.tail x)
    change f (Fin.cons (x 0) (Fin.tail x)) = _ at hx
    rw [Fin.cons_self_tail] at hx
    rw [hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_one, Subsingleton.elim (Fin.tail x) default]
    simp only [γ, Fin.cons_zero]
    exact mul_comm _ _
  | succ n ih =>
    intro G _ _ _ K L f hf
    obtain ⟨N, α, β, hsum⟩ :=
      exists_biInvariant_tensor_expansion _ (pullback_finConsHomeomorph_mem_biInvariant hf)
    have hβ (j : Fin N) := ih (fun i : Fin (n + 1) => G i.succ) (K := fun i => K i.succ)
      (L := fun i => L i.succ) (β j).val (β j).property
    choose N' γ hγ using hβ
    let S := Σ j : Fin N, Fin (N' j)
    let δ (s : S) : ∀ i, biInvariant (K i) (L i) := Fin.cons (α s.1) (γ s.1 s.2)
    have hδ (x : ∀ i, G i) : f x = ∑ s : S, ∏ i, (δ s i).val (x i) := by
      have hx := hsum (x 0) (Fin.tail x)
      change f (Fin.cons (x 0) (Fin.tail x)) = _ at hx
      rw [Fin.cons_self_tail] at hx
      rw [hx, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγ j (Fin.tail x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [δ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    let e := Fintype.equivFin S
    refine ⟨Fintype.card S, fun j => δ (e.symm j), fun x => ?_⟩
    rw [hδ]
    exact Fintype.sum_equiv e _ _ (fun s => by simp)

theorem biInvariantPiTensorExpansion : BiInvariantPiTensorExpansionStatement (G := G) := by
  intro hn K L f hf
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact succ_expansion n' G f hf

end Langlands.Hecke.TestFunction
