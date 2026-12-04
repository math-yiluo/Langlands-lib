import Langlands.BaseChange.AuxiliaryResidueRigidity
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrices over a finite field of maximal multiplicative order

Let `k` be a finite field with `q` elements and `A ∈ M_N(k)`, `N > 0`, a matrix whose
multiplicative order is `q^N - 1`. Then `k[A]` is a field with `q^N` elements, `k[A^{q-1}]`
is already all of `k[A]`, and the commutant of `A` is `k[A]`. Consequently `A` satisfies the
residue conditions `IsRigidResidue A (q - 1) (q^N - 1)` of the congruence argument in
`Langlands.BaseChange.AuxiliaryResidueRigidity`, which follows the proof of Lemma 2 of
Henniart–Herb, Appendix A.5 (printed p. 189). Such matrices exist: the matrix of
multiplication by a generator of the multiplicative group of an extension of degree `N`.
Maximal multiplicative order is the choice made here; Henniart–Herb, Appendix A.1 (printed
p. 185), only require the residue to generate the extension of degree `N` as a field.
-/

noncomputable section

open Polynomial

namespace Langlands.BaseChange.ResidueRigidity

open scoped Classical Matrix

variable {k : Type*} [Field k] [Fintype k] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype k] in
/-- An element commuting with `A` commutes with every element of `k[A]`. -/
theorem commute_of_mem_adjoin {P A x : Matrix n n k} (hP : Commute P A)
    (hx : x ∈ Algebra.adjoin k {A}) : Commute P x := by
  have hle : Algebra.adjoin k {A} ≤ Subalgebra.centralizer k {P} := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy, SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact hP.eq
  have h := hle hx
  rw [Subalgebra.mem_centralizer_iff] at h
  exact h P rfl

omit [Fintype k] in
theorem aeval_mem_span_pow (A : Matrix n n k) (hn : 0 < Fintype.card n) (p : k[X]) :
    aeval A p ∈
      Submodule.span k (Set.range fun i : Fin (Fintype.card n) => A ^ (i : ℕ)) := by
  rw [Matrix.aeval_eq_aeval_mod_charpoly]
  have hdeg : (p %ₘ A.charpoly).natDegree < Fintype.card n := by
    have hne : A.charpoly ≠ 1 := fun h => by
      have := Matrix.charpoly_natDegree_eq_dim A
      rw [h, natDegree_one] at this
      omega
    have := Polynomial.natDegree_modByMonic_lt p (Matrix.charpoly_monic A) hne
    rwa [Matrix.charpoly_natDegree_eq_dim] at this
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)

omit [Fintype k] in
/-- `k[A]` has dimension at most `N` (Cayley–Hamilton). -/
theorem finrank_adjoin_le (A : Matrix n n k) (hn : 0 < Fintype.card n) :
    Module.finrank k (Algebra.adjoin k {A}) ≤ Fintype.card n := by
  have hle : Subalgebra.toSubmodule (Algebra.adjoin k {A}) ≤
      Submodule.span k (Set.range fun i : Fin (Fintype.card n) => A ^ (i : ℕ)) := by
    intro x hx
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    exact aeval_mem_span_pow A hn p
  calc Module.finrank k (Algebra.adjoin k {A}) =
        Module.finrank k (Subalgebra.toSubmodule (Algebra.adjoin k {A})) :=
          (Subalgebra.finrank_toSubmodule _).symm
    _ ≤ Module.finrank k (Submodule.span k
        (Set.range fun i : Fin (Fintype.card n) => A ^ (i : ℕ))) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Fintype.card n)) := finrank_range_le_card _
    _ = Fintype.card n := Fintype.card_fin _

omit [Fintype k] in
/-- A matrix with `A ^ Q = 1`, `Q ≠ 0`, is a unit. -/
theorem isUnit_of_pow_eq_one_of_ne_zero {A : Matrix n n k} {Q : ℕ} (hQ : Q ≠ 0) (h : A ^ Q = 1) :
    IsUnit A := by
  obtain ⟨Q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ
  exact ⟨⟨A, A ^ Q', by rw [← pow_succ', h], by rw [← pow_succ, h]⟩, rfl⟩

/-- The number of elements of a subalgebra of `M_N(k)` is `q` to its dimension. -/
theorem card_subalgebra (S : Subalgebra k (Matrix n n k)) :
    (Finset.univ.filter (· ∈ S)).card = Fintype.card k ^ Module.finrank k S := by
  rw [← Module.card_eq_pow_finrank (K := k) (V := S), Fintype.card_subtype]

/-- Lower bound for the size of a subalgebra containing the powers of an element of
order `L`. -/
theorem card_le_of_orderOf (hn : 0 < Fintype.card n)
    (S : Subalgebra k (Matrix n n k)) {B : Matrix n n k} (hB : B ∈ S) {L : ℕ} (hL : orderOf B = L)
    (hL0 : L ≠ 0) :
    L + 1 ≤ (Finset.univ.filter (· ∈ S)).card := by
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  have hBu : IsUnit B := isUnit_of_pow_eq_one_of_ne_zero hL0 (hL ▸ pow_orderOf_eq_one B)
  set T : Finset (Matrix n n k) := (Finset.range L).image (fun i => B ^ i)
  have hT : T.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (x := B) (by rw [hL]; exact Finset.mem_range.1 hi)
      (by rw [hL]; exact Finset.mem_range.1 hj) hij
  have h0 : (0 : Matrix n n k) ∉ T := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact (hBu.pow i).ne_zero hi
  have hsub : insert 0 T ⊆ Finset.univ.filter (· ∈ S) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact S.zero_mem
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact S.pow_mem hB i
  calc L + 1 = (insert 0 T).card := by rw [Finset.card_insert_of_notMem h0, hT]
    _ ≤ _ := Finset.card_le_card hsub

omit [Fintype n] [DecidableEq n] in
theorem two_le_card : 2 ≤ Fintype.card k := Fintype.one_lt_card

section MaximalOrder

variable (hn : 0 < Fintype.card n) {A : Matrix n n k}
  (hA : orderOf A = Fintype.card k ^ Fintype.card n - 1)
include hn hA

theorem orderOf_ne_zero : orderOf A ≠ 0 := by
  rw [hA]
  have h2 := two_le_card (k := k)
  have : 2 ≤ Fintype.card k ^ Fintype.card n :=
    h2.trans (Nat.le_self_pow hn.ne' _)
  omega

/-- `k[A]` has dimension `N`, and its nonzero elements are the powers of `A`. -/
theorem finrank_adjoin_eq_and_eq_pow :
    Module.finrank k (Algebra.adjoin k {A}) = Fintype.card n ∧
      ∀ x ∈ Algebra.adjoin k {A}, x ≠ 0 → ∃ i, x = A ^ i := by
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  set S := Algebra.adjoin k {A}
  set Q := Fintype.card k ^ Fintype.card n - 1 with hQ
  have hQ0 : Q ≠ 0 := hA ▸ orderOf_ne_zero hn hA
  have hq := two_le_card (k := k)
  have hqN : Q + 1 = Fintype.card k ^ Fintype.card n := by
    have : 1 ≤ Fintype.card k ^ Fintype.card n := Nat.one_le_pow _ _ (by omega)
    omega
  have hAS : A ∈ S := Algebra.subset_adjoin rfl
  have hcard := card_subalgebra S
  have hle := finrank_adjoin_le A hn
  have hlow := card_le_of_orderOf hn S hAS hA hQ0
  have hfin : Module.finrank k S = Fintype.card n := by
    apply le_antisymm hle
    have h1 : Fintype.card k ^ Fintype.card n ≤ Fintype.card k ^ Module.finrank k S := by
      rw [← hcard, ← hqN]; exact hlow
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  refine ⟨hfin, ?_⟩
  intro x hx hx0
  set T : Finset (Matrix n n k) := (Finset.range Q).image (fun i => A ^ i)
  have hAu : IsUnit A := isUnit_of_pow_eq_one_of_ne_zero hQ0 (hA ▸ pow_orderOf_eq_one A)
  have hT : T.card = Q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (x := A) (by rw [hA]; exact Finset.mem_range.1 hi)
      (by rw [hA]; exact Finset.mem_range.1 hj) hij
  have hsub : T ⊆ (Finset.univ.filter (· ∈ S)).erase 0 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨(hAu.pow i).ne_zero,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, S.pow_mem hAS i⟩⟩
  have hcard' : ((Finset.univ.filter (· ∈ S)).erase 0).card ≤ T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, S.zero_mem⟩),
      hcard, hfin, hT]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard'
  have hxm : x ∈ (Finset.univ.filter (· ∈ S)).erase 0 :=
    Finset.mem_erase.2 ⟨hx0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  rw [← heq] at hxm
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxm
  exact ⟨i, rfl⟩

/-- `k[A^{q-1}] = k[A]`. -/
theorem mem_adjoin_pow :
    A ∈ Algebra.adjoin k {A ^ (Fintype.card k - 1)} := by
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  set S := Algebra.adjoin k {A}
  set T := Algebra.adjoin k {A ^ (Fintype.card k - 1)}
  set q := Fintype.card k
  set N := Fintype.card n
  have hq := two_le_card (k := k)
  have hfin := (finrank_adjoin_eq_and_eq_pow hn hA).1
  have hTS : T ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2
    (S.pow_mem (Algebra.subset_adjoin rfl) _))
  have hdvd : q - 1 ∣ orderOf A := by
    rw [hA]
    simpa using Nat.sub_dvd_pow_sub_pow q 1 N
  set L := orderOf A / (q - 1)
  have hL : orderOf (A ^ (q - 1)) = L := orderOf_pow_of_dvd (by omega) hdvd
  have hLmul : L * (q - 1) = q ^ N - 1 := by
    rw [← hA]; exact Nat.div_mul_cancel hdvd
  have hL0 : L ≠ 0 := by
    intro h
    rw [h, zero_mul] at hLmul
    have : 2 ≤ q ^ N := hq.trans (Nat.le_self_pow hn.ne' _)
    omega
  have hLge : q ^ (N - 1) ≤ L := by
    have h1 : q ^ (N - 1) * (q - 1) ≤ L * (q - 1) := by
      rw [hLmul]
      have hN : q ^ N = q ^ (N - 1) * q := by
        rw [← pow_succ]; congr 1; omega
      rw [hN, Nat.mul_sub_one]
      have : 1 ≤ q ^ (N - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hlow := card_le_of_orderOf hn T (Algebra.subset_adjoin rfl) hL hL0
  rw [card_subalgebra T] at hlow
  have hlow' : L + 1 ≤ q ^ Module.finrank k T := hlow
  have hTfin : N ≤ Module.finrank k T := by
    have h1 : q ^ (N - 1) < q ^ Module.finrank k T := by omega
    have := (Nat.pow_lt_pow_iff_right (by omega)).1 h1
    omega
  have hTfin' : Module.finrank k T = Module.finrank k S := by
    apply le_antisymm _ (hfin ▸ hTfin)
    exact Submodule.finrank_mono (Subalgebra.toSubmodule.monotone hTS)
  have : T = S := Subalgebra.eq_of_le_of_finrank_eq hTS hTfin'
  rw [this]
  exact Algebra.subset_adjoin rfl

/-- **Matrices of maximal multiplicative order satisfy the residue conditions.** -/
theorem isRigidResidue_of_orderOf :
    IsRigidResidue A (Fintype.card k - 1) (Fintype.card k ^ Fintype.card n - 1) := by
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  have hq := two_le_card (k := k)
  obtain ⟨hfin, hpow⟩ := finrank_adjoin_eq_and_eq_pow hn hA
  have hQ0 := orderOf_ne_zero hn hA
  have hAu : IsUnit A := isUnit_of_pow_eq_one_of_ne_zero hQ0 (pow_orderOf_eq_one A)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact commute_of_mem_adjoin hP (mem_adjoin_pow hn hA)
  · intro P hP
    -- the action on a nonzero vector identifies `k[A]` with `k^N`
    obtain ⟨i₀⟩ := this
    set v : n → k := Pi.single i₀ 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h i₀
      simp [v] at this
    set S := Algebra.adjoin k {A}
    let φ : S →ₗ[k] (n → k) :=
      { toFun := fun x => (x : Matrix n n k) *ᵥ v
        map_add' := fun x y => by simp [Matrix.add_mulVec]
        map_smul' := fun c x => by simp [Matrix.smul_mulVec] }
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      have hx0' : (x : Matrix n n k) ≠ 0 := fun h => hx0 (Subtype.ext h)
      obtain ⟨i, hi⟩ := hpow x x.2 hx0'
      have hxu : IsUnit (x : Matrix n n k) := hi ▸ hAu.pow i
      apply hv
      have : (x : Matrix n n k) *ᵥ v = 0 := hx
      obtain ⟨u, hu⟩ := hxu
      calc v = ((u⁻¹ : (Matrix n n k)ˣ) : Matrix n n k) *ᵥ ((u : Matrix n n k) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        _ = 0 := by rw [hu, this, Matrix.mulVec_zero]
    have hφs : Function.Surjective φ := by
      have hdim : Module.finrank k S = Module.finrank k (n → k) := by
        rw [hfin, Module.finrank_fintype_fun_eq_card]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hφ
    obtain ⟨x₀, hx₀⟩ := hφs (P *ᵥ v)
    have hcommS : ∀ y ∈ S, Commute P y := fun y hy => commute_of_mem_adjoin hP hy
    have hSc : ∀ y ∈ S, Commute (x₀ : Matrix n n k) y := by
      intro y hy
      have h1 : Commute A y := commute_of_mem_adjoin (Commute.refl A) hy
      exact (commute_of_mem_adjoin h1.symm x₀.2).symm
    have hPx : P = x₀ := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro w
      obtain ⟨y, rfl⟩ := hφs w
      change P *ᵥ ((y : Matrix n n k) *ᵥ v) = (x₀ : Matrix n n k) *ᵥ ((y : Matrix n n k) *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hcommS y y.2).eq,
        (hSc y y.2).eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      exact hx₀.symm
    have hx₀m : (x₀ : Matrix n n k) ∈ (aeval (R := k) A).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact x₀.2
    obtain ⟨p, hp⟩ := hx₀m
    exact ⟨p, hPx.trans hp.symm⟩
  · intro p hp
    have hm : aeval A p ∈ Algebra.adjoin k {A} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := hpow _ hm hp
    rw [hi]
    exact hAu.pow i
  · rw [← hA]; exact pow_orderOf_eq_one A
  · have h1 : 1 ≤ Fintype.card k ^ Fintype.card n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn.ne',
      Nat.cast_one, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  · intro w hw
    exact FiniteField.pow_card_sub_one_eq_one w hw

end MaximalOrder

/-- **Existence.** Over a finite field with `q` elements there is an `N × N` matrix of
multiplicative order `q^N - 1`: the matrix, in a basis, of multiplication by a generator of the
multiplicative group of an extension of degree `N`. -/
theorem exists_matrix_orderOf (k : Type*) [Field k] [Fintype k] {N : ℕ} (hN : 0 < N) :
    ∃ A : Matrix (Fin N) (Fin N) k, orderOf A = Fintype.card k ^ N - 1 := by
  obtain ⟨p, hchar⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero N := ⟨hN.ne'⟩
  let L := FiniteField.Extension k p N
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  let b := Module.finBasisOfFinrankEq k L (FiniteField.finrank_extension k p N)
  refine ⟨Algebra.leftMulMatrix b (α : L), ?_⟩
  have h1 := orderOf_injective (Algebra.leftMulMatrix b).toMonoidHom
    (Algebra.leftMulMatrix_injective b) (α : L)
  change orderOf (Algebra.leftMulMatrix b (α : L)) = orderOf (α : L) at h1
  rw [h1, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_units,
    FiniteField.natCard_extension, Nat.card_eq_fintype_card]

end Langlands.BaseChange.ResidueRigidity
