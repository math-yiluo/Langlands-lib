import Langlands.Algebra.PTorsionHopf.PrimitiveGeneration

/-! # Reduced monomials in primitive coordinates -/

noncomputable section

namespace Langlands.Algebra.PTorsionHopf

open Coalgebra WithConv

variable {k A : Type*} [Field k] [CommRing A] {r : ℕ}

/-- The products with each exponent strictly less than `p`. -/
def reducedMonomial (p : ℕ) (b : Fin r → A) (γ : Fin r → Fin p) : A :=
  ∏ i, b i ^ (γ i : ℕ)

section Dual

variable [Bialgebra k A] [IsCocomm k A] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {b : Fin r → A} (hb : ∀ i, Bialgebra.IsPrimitiveElem k (b i))
  {ξ : Fin r → WithConv (A →ₗ[k] k)} (hξ : ∀ i, ξ i ∈ augIdeal (k := k) (A := A))
  (hξb : ∀ i j, ξ i (b j) = if i = j then 1 else 0)

omit [CharP k p] in
include hb hξ hξb in
private theorem pair_reducedMonomial (γ δ : Fin r → Fin p)
    (hle : ∑ i, (δ i : ℕ) ≤ ∑ i, (γ i : ℕ)) :
    dualMonomial ξ (fun i => (γ i : ℕ)) (reducedMonomial p b δ) =
      if δ = γ then ((∏ i, (γ i : ℕ).factorial : ℕ) : k) else 0 := by
  classical
  let S : Finset (Σ _ : Fin r, ℕ) := Finset.univ.sigma fun i => Finset.range (δ i : ℕ)
  have hs : S.card = ∑ i, (δ i : ℕ) := by simp [S, Finset.card_sigma]
  have he : reducedMonomial p b δ = ∏ v ∈ S, b v.1 := by
    simp [reducedMonomial, S, Finset.prod_sigma]
  rw [he]
  rcases hle.eq_or_lt with h | h
  · have hl : labelCount Sigma.fst S = fun i => (δ i : ℕ) := by
      funext i
      simp only [labelCount, S]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_sigma]
      simp only [Finset.sum_boole, Nat.cast_id]
      simp
      rw [Finset.sum_eq_single i (fun x _ hx => by rw [ite_eq_right hx, Finset.card_empty])
        (by simp), ite_eq_left rfl, Finset.card_range]
    rw [dualMonomial_apply_prod hb hξ hξb Sigma.fst _ _ rfl S (hs.trans h), hl]
    have hiff : (fun i => (δ i : ℕ)) = (fun i => (γ i : ℕ)) ↔ δ = γ :=
      ⟨fun h => funext fun i => Fin.ext (congrFun h i), fun h => h ▸ rfl⟩
    simp only [hiff]
  · have hne : δ ≠ γ := by rintro rfl; exact lt_irrefl _ h
    rw [ite_eq_right hne]
    exact apply_prod_eq_zero_of_card_lt (fun v => b v.1) _ _
      (dualMonomial_mem hξ _) S (fun v _ => hb v.1) (hs.trans_lt h)

include hb hξ hξb in
theorem linearIndependent_reducedMonomial_of_pairing :
    LinearIndependent k (reducedMonomial p b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun δ => c δ ≠ 0)
  obtain ⟨γ, hγ, hmax⟩ := s.exists_max_image (fun δ => ∑ j, (δ j : ℕ))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let t := dualMonomial ξ (fun j => (γ j : ℕ))
  have he := congrArg t.ofConv hc
  rw [map_sum, map_zero, Finset.sum_eq_single γ] at he
  · rw [map_smul, smul_eq_mul] at he
    change c γ * dualMonomial ξ _ (reducedMonomial p b γ) = 0 at he
    rw [pair_reducedMonomial p hb hξ hξb γ γ le_rfl, ite_eq_left rfl] at he
    exact mul_ne_zero (Finset.mem_filter.mp hγ).2
      (factorial_prod_ne_zero p (fun i => (γ i).isLt)) he
  · intro δ _ hne
    by_cases h : c δ = 0
    · rw [h, zero_smul, map_zero]
    rw [map_smul, smul_eq_mul]
    change c δ * dualMonomial ξ _ (reducedMonomial p b δ) = 0
    rw [pair_reducedMonomial p hb hξ hξb γ δ
      (hmax δ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), ite_eq_right hne, mul_zero]
  · simp

/-- A basis of a space of primitives gives independent reduced monomials. -/
theorem linearIndependent_reducedMonomial {V : Submodule k A} (bV : Module.Basis (Fin r) k V)
    (hV : ∀ i, Bialgebra.IsPrimitiveElem k (bV i : A)) :
    LinearIndependent k (reducedMonomial p (fun i => (bV i : A))) := by
  obtain ⟨P, hP⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let ξ : Fin r → WithConv (A →ₗ[k] k) := fun i =>
    toConv (bV.coord i ∘ₗ P) - toConv (bV.coord i ∘ₗ P) 1 • 1
  apply linearIndependent_reducedMonomial_of_pairing p hV
    (ξ := ξ) (fun _ => sub_smul_one_mem_augIdeal _)
  intro i j
  have hj : P (bV j : A) = bV j := LinearMap.congr_fun hP (bV j)
  dsimp only [ξ]
  rw [sub_apply', smul_apply', one_apply', (hV j).counit_eq_zero, mul_zero, sub_zero]
  change bV.coord i (P (bV j : A)) = _
  simp only [hj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, (show j = i ↔ i = j from eq_comm)]

end Dual

section Span

variable [Algebra k A] (p : ℕ) [Fact p.Prime] (b : Fin r → A)

private theorem prod_single_pow (i : Fin r) (n : ℕ) :
    ∏ j, b j ^ (Pi.single i n : Fin r → ℕ) j = b i ^ n := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem prod_mem_span_reducedMonomial
    (hp : ∀ i, b i ^ p ∈ Submodule.span k (Set.range b)) (γ : Fin r → ℕ) :
    (∏ i, b i ^ γ i) ∈ Submodule.span k (Set.range (reducedMonomial p b)) := by
  induction γ using WellFounded.induction (measure (fun δ : Fin r → ℕ => ∑ i, δ i)).wf with
  | h γ ih =>
    by_cases h : ∀ i, γ i < p
    · exact Submodule.subset_span ⟨fun i => ⟨γ i, h i⟩, rfl⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    let η := Function.update γ i (γ i - p)
    have he : γ = η + Pi.single i p := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [η, Nat.sub_add_cancel hi]
      · simp [η, hj]
    have deg (j : Fin r) (n : ℕ) :
        ∑ l, (η + Pi.single j n : Fin r → ℕ) l = (∑ l, η l) + n := by
      simp [Finset.sum_add_distrib, Pi.single_apply]
    rw [he]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow]
    have hbi := hp i
    generalize b i ^ p = x at hbi ⊢
    induction hbi using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hlt : ∑ l, (η + Pi.single j 1 : Fin r → ℕ) l < ∑ l, γ l := by
        rw [deg, he, deg]
        exact Nat.add_lt_add_left (Fact.out : p.Prime).one_lt _
      simpa only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow, pow_one]
        using ih (η + Pi.single j 1) hlt
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- Linear relations expressing the `p`-th powers in the generators suffice to
reduce every monomial to a linear combination of reduced monomials. -/
theorem adjoin_eq_span_reducedMonomial
    (hp : ∀ i, b i ^ p ∈ Submodule.span k (Set.range b)) :
    (Algebra.adjoin k (Set.range b)).toSubmodule =
      Submodule.span k (Set.range (reducedMonomial p b)) := by
  apply le_antisymm
  · rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro x hx
    have hx' : ∃ γ : Fin r → ℕ, (∏ i, b i ^ γ i) = x := by
      change x ∈ Submonoid.closure (Set.range b) at hx
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨Pi.single i 1, by rw [prod_single_pow, pow_one]⟩
      | one => exact ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨γ, rfl⟩ := hx
        obtain ⟨δ, rfl⟩ := hy
        exact ⟨γ + δ, by simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]⟩
    obtain ⟨γ, rfl⟩ := hx'
    exact prod_mem_span_reducedMonomial p b hp γ
  · apply Submodule.span_le.mpr
    rintro _ ⟨γ, rfl⟩
    exact Subalgebra.prod_mem _ fun i _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

end Span

end Langlands.Algebra.PTorsionHopf
