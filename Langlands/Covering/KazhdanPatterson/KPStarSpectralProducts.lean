import Langlands.Covering.KazhdanPatterson.KPStarTensorSymbol
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity

/-! # Products over spectral factors and pairs of roots -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial UniqueFactorizationMonoid Classical

section Pairs

variable {α M : Type} [CommMonoid M] (f : α → α → M) (hf : ∀ i j, f i j = f j i)

/-- The product of a symmetric function over unordered pairs of occurrences. -/
def pairs (s : Multiset α) : M :=
  Multiset.recOn (C := fun _ => M) s 1 (fun i t p => (t.map (f i)).prod * p)
    (fun i j t p => by
      apply heq_of_eq
      simp only [Multiset.map_cons, Multiset.prod_cons, hf i j]
      ac_rfl)

include hf in
theorem pairs_cons (i : α) (s : Multiset α) :
    pairs f hf (i ::ₘ s) = (s.map (f i)).prod * pairs f hf s := by
  rw [pairs, Multiset.recOn_cons]
  rfl

theorem pairs_add (s t : Multiset α) : pairs f hf (s + t) =
    pairs f hf s * pairs f hf t * (s.map fun i => (t.map (f i)).prod).prod := by
  induction s using Multiset.induction with
  | empty => simp [show pairs f hf 0 = 1 by rw [pairs, Multiset.recOn_0]]
  | cons i s ih =>
    rw [Multiset.cons_add, pairs_cons, ih, pairs_cons, Multiset.map_add, Multiset.prod_add,
      Multiset.map_cons, Multiset.prod_cons]
    ac_rfl

theorem pairs_fin {r : ℕ} (x : Fin r → α) :
    pairs f hf (Finset.univ.val.map x) = ∏ p : KPIndexPair r, f (x p.1.1) (x p.1.2) := by
  let g (i j : Fin r) := if i < j then f (x i) (x j) else 1
  have h (s : Finset (Fin r)) : pairs f hf (s.val.map x) = ∏ i ∈ s, ∏ j ∈ s, g i j := by
    induction s using Finset.induction_on with
    | empty => simp [pairs, Multiset.recOn_0]
    | @insert i s hi ih =>
      rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, pairs_cons, ih,
        Finset.prod_insert hi]
      simp only [Finset.prod_insert hi, Finset.prod_mul_distrib,
        show g i i = 1 by simp [g], one_mul, ← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib, Multiset.map_map, Finset.prod_eq_multiset_prod]
      congr 1
      apply Multiset.map_congr rfl
      intro j hj
      rcases lt_or_gt_of_ne (show i ≠ j from fun he => hi (he ▸ hj)) with hij | hji
      · simp [g, hij, hij.asymm]
      · simp [g, hji, hji.asymm, hf (x j) (x i)]
  rw [h, ← Fintype.prod_prod_type' g]
  change (∏ p : Fin r × Fin r, if p.1 < p.2 then f (x p.1) (x p.2) else 1) = _
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) _

end Pairs

section Roots

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem shift_mul {P Q : F[X]} (hp : P.Monic) (hq : Q.Monic) (a : E) :
    shift (P * Q) a = shift P a * shift Q a := by
  rw [shift, shift, shift, natDegree_mul hp.ne_zero hq.ne_zero, pow_add, map_mul]
  ac_rfl

theorem shift_prod {Q : F[X]} (hq : Q.Monic) (a : E) :
    shift Q a = ((normalizedFactors Q).map (fun q => shift q a)).prod := by
  have h (s : Multiset F[X]) (hs : ∀ q ∈ s, Monic q) :
      shift s.prod a = (s.map fun q => shift q a).prod := by
    induction s using Multiset.induction with
    | empty => simp [shift]
    | cons q s ih =>
      have ht := fun p (hp : p ∈ s) => hs p (Multiset.mem_cons_of_mem hp)
      rw [Multiset.prod_cons, shift_mul (hs q (by simp)) (by simpa using monic_multiset_prod_of_monic s id ht),
        ih ht, Multiset.map_cons, Multiset.prod_cons]
  have he := h (normalizedFactors Q) fun q hq' =>
    ((Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hq').2.1
  rwa [prod_normalizedFactors_eq hq.ne_zero, hq.normalize_eq_self] at he

variable [IsAlgClosed E]

theorem shift_roots {Q : F[X]} (hq : Q.Monic) (a : E) :
    shift Q a = ((Q.aroots E).map (fun b => a + b)).prod := by
  have h := IsAlgClosed.splits (Q.map (algebraMap F E))
  have hc : (Q.aroots E).card = Q.natDegree := by
    rw [aroots_def, ← h.natDegree_eq_card_roots, natDegree_map]
  rw [shift, h.aeval_eq_prod_aroots_of_monic hq]
  have he : (fun b : E => -a - b) = Neg.neg ∘ (fun b => a + b) := by
    funext b
    simp [sub_eq_add_neg, add_comm]
  rw [he, ← Multiset.map_map, Multiset.prod_map_neg, Multiset.card_map, hc,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

variable [CharZero F]
private theorem adjoinRoot_norm_eq_prod_aroots (P : F[X]) [hP : Fact (Irreducible P)]
    (u : AdjoinRoot P) (f : E → E)
    (hf : ∀ τ : AdjoinRoot P →ₐ[F] E, τ u = f (τ (AdjoinRoot.root P))) :
    algebraMap F E (Algebra.norm F u) = ((P.aroots E).map f).prod := by
  classical
  let pb := AdjoinRoot.powerBasis hP.out.ne_zero
  let : FiniteDimensional F (AdjoinRoot P) := pb.finite
  let e := AdjoinRoot.equiv E F P hP.out.ne_zero
  rw [Algebra.norm_eq_prod_embeddings _ _ u,
    Fintype.prod_equiv e (fun τ => τ u) (fun x => f x.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hP.out.separable.map)]
    intro x
    rfl
  · intro τ
    rw [hf]
    congr 1

omit [CharZero F] [IsAlgClosed E] in
private theorem aroots_eq_bind_normalizedFactors {χ : F[X]} (hχ : χ.Monic) :
    χ.aroots E = (normalizedFactors χ).bind (fun P => P.aroots E) := by
  let s := normalizedFactors χ
  have hp : s.prod = χ := (prod_normalizedFactors_eq hχ.ne_zero).trans hχ.normalize_eq_self
  change (χ.map (algebraMap F E)).roots = s.bind (fun P => (P.map (algebraMap F E)).roots)
  rw [← hp, Polynomial.map_multiset_prod, roots_multiset_prod, Multiset.bind_map]
  intro h
  obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.mp h
  exact (prime_of_normalized_factor _ hP).ne_zero ((Polynomial.map_eq_zero_iff
    (algebraMap F E).injective).mp hP0)

/-- Norm of the tautological root. -/
def rootNorm (P : F[X]) : F :=
  if h : Irreducible P then
    haveI : Fact (Irreducible P) := ⟨h⟩
    haveI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis h.ne_zero).finite
    Algebra.norm F (AdjoinRoot.root P)
  else 1

/-- Product of root sums from two factors, by a norm from the first root field. -/
def sumNorm (P Q : F[X]) : F :=
  if h : Irreducible P then
    haveI : Fact (Irreducible P) := ⟨h⟩
    haveI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis h.ne_zero).finite
    Algebra.norm F (shift Q (AdjoinRoot.root P))
  else 1

/-- Determinant computed from a characteristic polynomial. -/
def detRoots (P : F[X]) := ((normalizedFactors P).map rootNorm).prod

/-- All cross terms in the root-sum discriminant. -/
def cross (P Q : F[X]) := ((normalizedFactors P).map (fun p =>
  ((normalizedFactors Q).map (sumNorm p)).prod)).prod

theorem map_detRoots {P : F[X]} (hp : P.Monic) :
    algebraMap F E (detRoots P) = (P.aroots E).prod := by
  rw [detRoots, map_multiset_prod, Multiset.map_map, aroots_eq_bind_normalizedFactors hp,
      Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro p h
  have hi := (prime_of_normalized_factor _ h).irreducible
  let : Fact (Irreducible p) := ⟨hi⟩
  simp only [Function.comp_apply, rootNorm, dite_eq_left hi]
  simpa only [Multiset.map_id] using adjoinRoot_norm_eq_prod_aroots (E := E) p
    (AdjoinRoot.root p) id (fun _ => rfl)

theorem map_sumNorm {p q : F[X]} (hi : Irreducible p) (hq : q.Monic) :
    algebraMap F E (sumNorm p q) = ((p.aroots E).map fun a =>
      ((q.aroots E).map fun b => a+b).prod).prod := by
  let : Fact (Irreducible p) := ⟨hi⟩
  rw [sumNorm, dite_eq_left hi]
  apply adjoinRoot_norm_eq_prod_aroots
  intro τ
  rw [← shift_roots hq]
  simp only [shift, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply]

theorem map_cross {P Q : F[X]} (hp : P.Monic) (hq : Q.Monic) :
    algebraMap F E (cross P Q) = ((P.aroots E).map fun a =>
      ((Q.aroots E).map fun b => a+b).prod).prod := by
  rw [cross, map_multiset_prod, Multiset.map_map, aroots_eq_bind_normalizedFactors hp,
      aroots_eq_bind_normalizedFactors hq, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro p h
  dsimp only [Function.comp_apply]
  rw [map_multiset_prod, Multiset.map_map]
  simp only [Multiset.map_bind, Multiset.prod_bind]
  rw [Multiset.prod_map_prod_map (p.aroots E)]
  congr 1
  exact Multiset.map_congr rfl fun q hq' => map_sumNorm
    (prime_of_normalized_factor _ h).irreducible ((Polynomial.mem_normalizedFactors_iff
      hq.ne_zero).mp hq').2.1

end Roots
end Langlands.KazhdanPatterson.BlockStar
