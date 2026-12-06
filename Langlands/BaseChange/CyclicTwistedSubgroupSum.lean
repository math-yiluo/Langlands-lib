import Langlands.BaseChange.CyclicTupleConjugacy
import Mathlib.Algebra.BigOperators.Fin

/-! # Sums of twisted class functions over powers of a subgroup -/

noncomputable section

open Langlands.TraceFormula

namespace Langlands.BaseChange

universe u

open Classical in
/-- Let `Φ` be a function on tuples `Fin (e + 1) → H` in a finite group that is invariant
under the twisted conjugation `q ↦ x⁻¹ q (x ∘ ρ)`, where `ρ` is a cyclic permutation of
`Fin (e + 1)`. If two subgroups have the same order and meet every conjugacy class in the
same number of elements, then the sums of `Φ` over their `e + 1`-fold powers agree. -/
def CyclicTwistedSubgroupSumStatement : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] (e : ℕ) (ρ : Equiv.Perm (Fin (e + 1))),
    IsConj (finRotate (e + 1)) ρ →
    ∀ Φ : (Fin (e + 1) → H) → ℂ,
      (∀ x q : Fin (e + 1) → H, Φ (x⁻¹ * q * fun i => x (ρ i)) = Φ q) →
    ∀ P P' : Subgroup H, Nat.card P = Nat.card P' →
      (∀ c : H, Nat.card {y : H // y ∈ P ∧ IsConj c y} =
        Nat.card {y : H // y ∈ P' ∧ IsConj c y}) →
      ∑ q ∈ Finset.univ.filter (fun q : Fin (e + 1) → H => ∀ i, q i ∈ P), Φ q =
        ∑ q ∈ Finset.univ.filter (fun q : Fin (e + 1) → H => ∀ i, q i ∈ P'), Φ q

section Finite

variable {H : Type u} [Group H] [Fintype H]

open Classical in
/-- The tuples with entries in `P`, as tuples of elements of `P`. -/
private theorem sum_filter_eq_sum_pi (e : ℕ) (P : Subgroup H)
    (Φ : (Fin (e + 1) → H) → ℂ) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (e + 1) → H => ∀ i, q i ∈ P), Φ q =
      ∑ q : Fin (e + 1) → P, Φ (fun i => (q i : H)) := by
  rw [Finset.sum_subtype (p := fun q : Fin (e + 1) → H => ∀ i, q i ∈ P) _
    (fun q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Fintype.sum_equiv (Equiv.subtypePiEquivPi (p := fun _ (h : H) => h ∈ P)) _ _
    (fun _ => rfl)

omit [Fintype H] in
/-- The tuple `(1, …, 1, c)` has ordered product `c`. -/
private theorem prod_snoc_one (e : ℕ) (c : H) :
    (List.ofFn (@Fin.snoc e (fun _ => H) (1 : Fin e → H) c)).prod = c := by
  rw [splitOrderedProduct_snoc]
  have h1 : (List.ofFn (1 : Fin e → H)).prod = 1 := by
    rw [show (1 : Fin e → H) = fun _ => 1 from rfl, List.ofFn_const, List.prod_replicate,
      one_pow]
  rw [h1, one_mul]

omit [Fintype H] in
/-- A function invariant under twisted conjugation by the cyclic shift depends only on
the conjugacy class of the ordered product. -/
private theorem eq_of_isConj_prod (e : ℕ) (Ψ : (Fin (e + 1) → H) → ℂ)
    (hΨ : ∀ x q : Fin (e + 1) → H, Ψ (x⁻¹ * q * fun i => x (finRotate (e + 1) i)) = Ψ q)
    (q q' : Fin (e + 1) → H) (h : IsConj (List.ofFn q).prod (List.ofFn q').prod) :
    Ψ q = Ψ q' := by
  obtain ⟨x, hx⟩ := (cyclicTupleConjugacy H e q q').mpr h
  rw [← hx]
  exact (hΨ x q).symm

open Classical in
/-- A class function has the same sum over two subgroups that meet every conjugacy class in
the same number of elements. -/
private theorem sum_classFunction_eq (φ : H → ℂ) (hφ : ∀ c c', IsConj c c' → φ c = φ c')
    (P P' : Subgroup H)
    (hc : ∀ c : H, Nat.card {y : H // y ∈ P ∧ IsConj c y} =
      Nat.card {y : H // y ∈ P' ∧ IsConj c y}) :
    ∑ y : P, φ y = ∑ y : P', φ y := by
  let N : H → ℂ := fun c => ((Finset.univ.filter (fun z => IsConj c z)).card : ℂ)
  have hN (y : H) : N y ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact Finset.card_ne_zero.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl y⟩⟩
  have hNconj {c y : H} (h : IsConj c y) : N c = N y := by
    simp only [N]
    congr 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
  have hexp (y : H) :
      φ y = ∑ c : H, if IsConj c y then φ c / N c else 0 := by
    rw [← Finset.sum_filter]
    have hterm : ∀ c ∈ Finset.univ.filter (fun c => IsConj c y), φ c / N c = φ y / N y := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [hφ c y hc, hNconj hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun c => IsConj c y)).card =
        (Finset.univ.filter (fun z => IsConj y z)).card := by
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hcard]
    change φ y = N y * (φ y / N y)
    field_simp [hN y]
  have hsum (Q : Subgroup H) :
      ∑ y : Q, φ y = ∑ c : H, (Nat.card {y : H // y ∈ Q ∧ IsConj c y} : ℂ) * (φ c / N c) := by
    have h1 : ∑ y : Q, φ y = ∑ y ∈ Finset.univ.filter (fun y : H => y ∈ Q), φ y :=
      (Finset.sum_subtype _ (fun y => by simp) φ).symm
    rw [h1, Finset.sum_congr rfl (fun y _ => hexp y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum P, hsum P']
  simp only [hc]

end Finite

/-- Reindex by a permutation conjugating the cyclic shift to `ρ`, pass to the class function
of the ordered product, count the fibres of the ordered product on a subgroup, and compare
class intersections. -/
theorem cyclicTwistedSubgroupSum : CyclicTwistedSubgroupSumStatement.{u} := by
  classical
  intro H _ _ e ρ hρ Φ hΦ P P' hcard hc
  obtain ⟨σ, hσ⟩ := isConj_iff.mp hρ
  let Ψ : (Fin (e + 1) → H) → ℂ := fun q => Φ (fun i => q (σ⁻¹ i))
  have hΨ : ∀ x q : Fin (e + 1) → H,
      Ψ (x⁻¹ * q * fun i => x (finRotate (e + 1) i)) = Ψ q := by
    intro x q
    have h := hΦ (fun i => x (σ⁻¹ i)) (fun i => q (σ⁻¹ i))
    refine Eq.trans ?_ h
    simp only [Ψ]
    congr 1
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply]
    congr 2
    rw [← hσ]
    simp only [Equiv.Perm.mul_apply]
    exact (σ.symm_apply_apply _).symm
  let φ : H → ℂ := fun c => Ψ (@Fin.snoc e (fun _ => H) (1 : Fin e → H) c)
  have hΨφ (q : Fin (e + 1) → H) : Ψ q = φ (List.ofFn q).prod := by
    apply eq_of_isConj_prod e Ψ hΨ
    rw [prod_snoc_one]
  have hφ (c c' : H) (h : IsConj c c') : φ c = φ c' := by
    apply eq_of_isConj_prod e Ψ hΨ
    rwa [prod_snoc_one, prod_snoc_one]
  have hred (Q : Subgroup H) :
      ∑ q ∈ Finset.univ.filter (fun q : Fin (e + 1) → H => ∀ i, q i ∈ Q), Φ q =
        (Nat.card Q : ℂ) ^ e * ∑ y : Q, φ y := by
    rw [sum_filter_eq_sum_pi]
    have hcoe (q : Fin (e + 1) → Q) :
        (((List.ofFn q).prod : Q) : H) = (List.ofFn (fun i => (q i : H))).prod := by
      rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
      rfl
    have h1 : ∑ q : Fin (e + 1) → Q, Φ (fun i => (q i : H)) =
        ∑ q : Fin (e + 1) → Q, φ ((List.ofFn q).prod : Q) := by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Q)) _ _ (fun q => ?_)
      rw [hcoe, ← hΨφ]
      simp only [Ψ, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
        Function.comp_apply, id_eq]
      congr 1
      funext i
      exact congrArg (fun j => (q j : H)) (σ.apply_symm_apply i).symm
    rw [h1, ← Finset.sum_fiberwise Finset.univ (fun q : Fin (e + 1) → Q => (List.ofFn q).prod),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfib := card_cyclicTuples_of_product (G := Q) e (fun g => g = c)
    rw [show Nat.card {g : Q // g = c} = 1 from Nat.card_unique, one_mul] at hfib
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfib
    exact_mod_cast hfib
  rw [hred P, hred P', hcard, sum_classFunction_eq φ hφ P P' hc]


end Langlands.BaseChange
