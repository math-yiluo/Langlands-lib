import Langlands.CommutativeAlgebra.DividedDifferenceFlat

/-! # The equational criterion for actions with divided differences -/

set_option autoImplicit false

namespace Langlands.CommutativeAlgebra

namespace DividedDifference

variable {A S G : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G A S]
  {n : ℕ} (f : Fin n → A)

/-- The extended submodule of relations with coefficients in `A`. -/
private def relations (S : Type*) [CommRing S] [Algebra A S] : Submodule S (Fin n → S) :=
  Submodule.span S {v | ∃ b : Fin n → A, (∑ i, f i * b i) = 0 ∧ ∀ i, algebraMap A S (b i) = v i}

private theorem trivial {x : Fin n → S} (hx : x ∈ relations f S) :
    Module.IsTrivialRelation f x := by
  classical
  obtain ⟨t, ht, hm⟩ := Submodule.mem_span_finite_of_mem_span hx
  let e := (Fintype.equivFin t).symm
  let v : Fin (Fintype.card t) → Fin n → S := fun i => (e i).val
  have hr : Set.range v = (t : Set (Fin n → S)) := by
    ext z
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).property, fun h =>
      ⟨e.symm ⟨z,h⟩, by simp [v]⟩⟩
  rw [← hr] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hm
  have h (j) : ∃ b : Fin n → A, (∑ i, f i * b i) = 0 ∧ ∀ i, algebraMap A S (b i) = v j i :=
    ht (e j).property
  choose b hb hval using h
  refine ⟨_, fun i j => b j i, c, fun i => ?_, hb⟩
  have hh := (congrFun hc i).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
  simpa only [Algebra.smul_def, hval, mul_comm] using hh

private theorem stable (g : G) {x : Fin n → S} (hx : x ∈ relations f S) :
    g • x ∈ relations f S := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have eq : g • y = y := by
      obtain ⟨b, _, hb⟩ := hy
      ext i
      simp only [Pi.smul_apply, ← hb, smul_algebraMap]
    exact eq.symm ▸ (show y ∈ relations f S from Submodule.subset_span hy)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a y _ hy =>
    have eq : g • (a • y) = (g • a) • (g • y) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, smul_mul']
    rw [eq]
    exact Submodule.smul_mem _ _ hy

private theorem all_diff {D : Set G} (hD : Subgroup.closure D = ⊤) {x : Fin n → S}
    (hx : ∀ g ∈ D, x - g • x ∈ relations f S) (g : G) : x - g • x ∈ relations f S := by
  have h : g ∈ Subgroup.closure D := hD.symm ▸ Subgroup.mem_top g
  induction h using Subgroup.closure_induction with
  | mem g hg => exact hx g hg
  | one => simp
  | mul a b _ _ ha hb =>
    have h := (relations f S).add_mem ha (stable f a hb)
    rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at h
  | inv a _ ha =>
    have h := (relations f S).neg_mem (stable f a⁻¹ ha)
    rwa [smul_sub, inv_smul_smul, neg_sub] at h

private theorem average [FaithfulSMul A S] [Fintype G] [Algebra.IsInvariant A S G]
    {x : Fin n → S} (hx : ∑ i, f i • x i = 0) :
    ∑ g : G, g • x ∈ relations f S := by
  have h (i : Fin n) : ∃ a : A, algebraMap A S a = ∑ g : G, g • x i := by
    apply Algebra.IsInvariant.isInvariant (G := G)
    intro g
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • x i)
  choose b hb using h
  apply Submodule.subset_span
  refine ⟨b, ?_, fun i => by simpa only [Finset.sum_apply, Pi.smul_apply] using hb i⟩
  apply FaithfulSMul.algebraMap_injective A S
  rw [map_sum, map_zero]
  simp_rw [map_mul, hb, ← Algebra.smul_def, Finset.smul_sum, ← smul_comm (_ : G) (_ : A)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, hx, smul_zero, Finset.sum_const_zero]

private theorem divide [IsDomain S] {x y : Fin n → S} (g : G) (hx : ∑ i, f i • x i = 0)
    {a : S} (ha : a ≠ 0) (hy : ∀ i, x i - g • x i = a * y i) : ∑ i, f i • y i = 0 := by
  apply mul_left_cancel₀ ha
  rw [mul_zero, Finset.mul_sum]
  simp_rw [mul_smul_comm, ← hy, smul_sub, ← smul_comm g (_ : A)]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hx, smul_zero, sub_zero]

end DividedDifference

open DividedDifference

theorem dividedDifferenceFlat : DividedDifferenceFlatStatement := by
  classical
  intro A S G _ _ _ _ _ _ _ _ _ _ hu D hD degree hdeg
  let := Fintype.ofFinite G
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x hx
  apply DividedDifference.trivial
  suffices ∀ m : ℕ, ∀ y : Fin n → S, (∑ i, f i • y i = 0) →
      (∀ i, y i ≠ 0 → degree (y i) < m) → y ∈ relations f S by
    exact this (Finset.univ.sup (fun i => degree (x i)) + 1) x hx fun i _ =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => degree (x j)) (Finset.mem_univ i))
  intro m
  induction m with
  | zero =>
    intro y _ hy
    have : y = 0 := funext fun i => Classical.byContradiction fun h => Nat.not_lt_zero _ (hy i h)
    rw [this]
    exact Submodule.zero_mem _
  | succ m ih =>
    intro y hy hbound
    have hgen (g : G) (hg : g ∈ D) : y - g • y ∈ relations f S := by
      obtain ⟨a, ha, hdiv⟩ := hdeg g hg
      choose z hz hlt using fun i => hdiv (y i)
      have hm := ih z (divide f g hy ha hz) fun i hi => by
        have hne : y i ≠ 0 := fun h => by
          have eq := hz i
          rw [h, smul_zero, sub_zero] at eq
          exact mul_ne_zero ha hi eq.symm
        exact lt_of_lt_of_le ((hlt i).resolve_left hi) (Nat.le_of_lt_succ (hbound i hne))
      have eq : y - g • y = a • z := funext hz
      rw [eq]
      exact Submodule.smul_mem _ _ hm
    have hsum := (relations f S).add_mem
      (show (∑ g : G, (y - g • y)) ∈ relations f S from
        (relations f S).sum_mem fun g _ => all_diff f hD hgen g)
      (average (G := G) f hy)
    rw [Finset.sum_sub_distrib, sub_add_cancel, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul S] at hsum
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at hsum
    simpa only [smul_smul, Units.inv_mul, one_smul] using
      (relations f S).smul_mem (↑u⁻¹ : S) hsum

end Langlands.CommutativeAlgebra
