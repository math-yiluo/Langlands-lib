import Langlands.BaseChange.AuxiliaryRegularElliptic
import Langlands.BaseChange.AuxiliaryRestrictionIntegral

/-! # Generators with irreducible residual restriction -/

noncomputable section
namespace Langlands.BaseChange
open ValuativeRel _root_.Polynomial ResidueRigidity
open scoped Classical

section Square

variable {k : Type*} [Field k] [Fintype k] {n : Type*} [Fintype n] [DecidableEq n]

/-- A square of a matrix of maximal order still generates an algebra of full degree. -/
private theorem finrank_square (hn : 0 < Fintype.card n) {A : Matrix n n k}
    (hA : orderOf A = Fintype.card k ^ Fintype.card n - 1) :
    Module.finrank k (Algebra.adjoin k {A ^ 2}) = Fintype.card n := by
  let S := Algebra.adjoin k {A ^ 2}
  have hq := two_le_card (k := k)
  have h0 : orderOf (A ^ 2) ≠ 0 := ne_zero_of_dvd_ne_zero (ResidueRigidity.orderOf_ne_zero hn hA)
    (orderOf_pow_dvd 2)
  have hl := card_le_of_orderOf hn S (Algebra.subset_adjoin rfl) rfl h0
  rw [card_subalgebra S] at hl
  have hd : orderOf A ∣ 2 * orderOf (A ^ 2) := orderOf_dvd_of_pow_eq_one (by
    rw [pow_mul, pow_orderOf_eq_one])
  have hle := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero h0)) hd
  rw [hA] at hle
  apply le_antisymm (finrank_adjoin_le _ hn)
  by_contra! hlt
  have hpow : Fintype.card k ^ (Module.finrank k S + 1) ≤ Fintype.card k ^ Fintype.card n :=
    Nat.pow_le_pow_right (by omega) hlt
  rw [pow_succ] at hpow
  have hlow := Nat.mul_le_mul_left (Fintype.card k ^ Module.finrank k S) hq
  change Fintype.card k ^ Module.finrank k S * Fintype.card k ≤ _ at hpow
  omega

/-- The square of a maximal-order matrix has irreducible characteristic polynomial. -/
theorem irreducible_charpoly_square_of_orderOf (hn : 0 < Fintype.card n) {X : Matrix n n k}
    (hX : orderOf X = Fintype.card k ^ Fintype.card n - 1) : Irreducible (X ^ 2).charpoly := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  let A := X ^ 2
  change Irreducible A.charpoly
  have hfin := finrank_square hn hX
  change Module.finrank k (Algebra.adjoin k {A}) = _ at hfin
  have hpow := (finrank_adjoin_eq_and_eq_pow hn hX).2
  have hsub : Algebra.adjoin k {A} ≤ Algebra.adjoin k {X} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ((Algebra.adjoin k {X}).pow_mem (Algebra.subset_adjoin rfl) 2))
  have hXu : IsUnit X := isUnit_of_pow_eq_one_of_ne_zero (ResidueRigidity.orderOf_ne_zero hn hX)
    (pow_orderOf_eq_one X)
  have hmon := Matrix.charpoly_monic A
  have hdeg := Matrix.charpoly_natDegree_eq_dim A
  refine ⟨not_isUnit_of_natDegree_pos _ (by omega), fun f g hfg => ?_⟩
  -- a factor annihilating `A` has degree at least `N`
  have hkey : ∀ p : Polynomial k, p ≠ 0 → aeval A p = 0 → Fintype.card n ≤ p.natDegree := by
    intro p hp hpA
    set q := p * C p.leadingCoeff⁻¹ with hq
    have hqmon : q.Monic := monic_mul_leadingCoeff_inv hp
    have hqA : aeval A q = 0 := by rw [hq, map_mul, hpA, zero_mul]
    have hqdeg : q.natDegree = p.natDegree := by
      rw [hq, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hp))]
    have hle : Subalgebra.toSubmodule (Algebra.adjoin k {A}) ≤
        Submodule.span k (Set.range fun i : Fin q.natDegree => A ^ (i : ℕ)) := by
      intro x hx
      rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨r, rfl⟩ := hx
      change aeval A r ∈ _
      rw [← aeval_modByMonic_eq_self_of_root (p := r) hqA]
      by_cases hq1 : q = 1
      · rw [hq1, modByMonic_one, map_zero]
        exact Submodule.zero_mem _
      have hdeg' : (r %ₘ q).natDegree < q.natDegree :=
        natDegree_modByMonic_lt r hqmon hq1
      rw [aeval_eq_sum_range' hdeg']
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)
    have h1 := Submodule.finrank_mono hle
    rw [Subalgebra.finrank_toSubmodule, hfin] at h1
    have h2 : Module.finrank k (Submodule.span k
        (Set.range fun i : Fin q.natDegree => A ^ (i : ℕ))) ≤ q.natDegree :=
      (finrank_range_le_card _).trans (le_of_eq (Fintype.card_fin _))
    omega
  have hCH : aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  rw [hfg, map_mul] at hCH
  have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact hmon.ne_zero hfg
  have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact hmon.ne_zero hfg
  have hdegfg : f.natDegree + g.natDegree = Fintype.card n := by
    rw [← hdeg, hfg, natDegree_mul hf0 hg0]
  -- Nonzero elements of `k[A]` are powers of `X`.
  by_cases hfA : aeval A f = 0
  · have := hkey f hf0 hfA
    right
    have hg : g.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := fun h => hg0 (by rw [h, C_0])
    exact isUnit_C.2 hc.isUnit
  · have hfm : aeval A f ∈ Algebra.adjoin k {A} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨f, rfl⟩
    obtain ⟨i, hi⟩ := hpow _ (hsub hfm) hfA
    have hgA : aeval A g = 0 := by
      have hu : IsUnit (aeval A f) := hi ▸ hXu.pow i
      exact (hu.mul_right_eq_zero).1 hCH
    have := hkey g hg0 hgA
    left
    have hf : f.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hf
    obtain ⟨c, rfl⟩ := hf
    have hc : c ≠ 0 := fun h => hf0 (by rw [h, C_0])
    exact isUnit_C.2 hc.isUnit

end Square

/-- The rank-one integral group contains an element whose restriction and squared
    restriction have irreducible reduction. Every element can also be moved into
    this locus by a power of the chosen element. -/
def CyclicInductionResidueGenerators : Prop :=
  ∀ {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type*} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {d : ℕ}, 0 < d →
    ∀ {b : Module.Basis (Fin d) F E} (hb : IsIntegralBasis b),
      Nat.card (IsLocalRing.ResidueField 𝒪[E]) = Nat.card (IsLocalRing.ResidueField 𝒪[F]) ^ d →
    ∀ {π : 𝒪[F]} {π' : 𝒪[E]}, Irreducible π → Irreducible π' → (π' : E) = algebraMap F E π →
    let P := fun w : Matrix.GeneralLinearGroup (Fin 1) 𝒪[E] =>
      Irreducible ((hb.restrictionIntegral 1 w.val).map (IsLocalRing.residue 𝒪[F])).charpoly
    ∃ δ, P δ ∧ P (δ ^ 2) ∧ ∀ x, ∃ i : ℕ, P (x * (δ ^ i)⁻¹ * δ)

set_option maxHeartbeats 1200000 in
theorem cyclicInductionResidueGenerators : CyclicInductionResidueGenerators := by
  intro F _ _ _ _ E _ _ _ _ _ d hd b hb hq π π' hπ hπ' hmap P
  let k := IsLocalRing.ResidueField 𝒪[E]
  let : Fintype k := Fintype.ofFinite _
  let : Fintype (IsLocalRing.ResidueField 𝒪[F]) := Fintype.ofFinite _
  change Nat.card k = _ at hq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq
  obtain ⟨A, hA⟩ := exists_matrix_orderOf k (N := 1) (by decide)
  have hA' : orderOf A = Fintype.card k ^ Fintype.card (Fin 1) - 1 := by simpa using hA
  have h1 : 0 < Fintype.card (Fin 1) := by simp
  have hAu := isUnit_of_pow_eq_one_of_ne_zero (ResidueRigidity.orderOf_ne_zero h1 hA')
    (pow_orderOf_eq_one A)
  let r := (IsLocalRing.residue 𝒪[E]).mapMatrix (m := Fin 1)
  let Z := A.map (Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[E])))
  have hZ : r Z = A := by
    ext i j
    exact Function.surjInv_eq IsLocalRing.residue_surjective (A i j)
  have hZu : IsUnit Z := isUnit_of_isUnit_map (residueData_of_irreducible hπ')
    (show IsUnit (r Z) from hZ.symm ▸ hAu)
  let δ := hZu.unit
  have hδ : r δ.val = A := hZ
  let R := ((IsLocalRing.residue 𝒪[F]).mapMatrix (m := Fin (1 * d))).comp (hb.restrictionIntegral 1)
  have hn : 0 < Fintype.card (Fin (1 * d)) := by simpa using hd
  have horder (w : Matrix.GeneralLinearGroup (Fin 1) 𝒪[E]) (hw : r w.val = A) :
      orderOf (R w.val) = Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ Fintype.card (Fin (1 * d)) - 1 := by
    have he : orderOf (R w.val) = orderOf (r w.val) :=
      hb.orderOf_map_residue_restrictionIntegral hπ hπ' hmap w.val
    rw [he, hw, hA, hq, pow_one, Fintype.card_fin, one_mul]
  refine ⟨δ, irreducible_charpoly_of_orderOf hn (horder δ hδ), ?_, ?_⟩
  · change Irreducible (R (δ.val ^ 2)).charpoly
    rw [map_pow]
    exact irreducible_charpoly_square_of_orderOf hn (horder δ hδ)
  intro x
  have hx : r x.val ∈ Algebra.adjoin k {A} := by
    have he : r x.val = algebraMap k (Matrix (Fin 1) (Fin 1) k) (r x.val 0 0) := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [he]
    exact Subalgebra.algebraMap_mem _ _
  obtain ⟨i, hi⟩ := (finrank_adjoin_eq_and_eq_pow h1 hA').2 _ hx (x.isUnit.map r).ne_zero
  refine ⟨i, irreducible_charpoly_of_orderOf hn (horder _ ?_)⟩
  have hi' : r x.val = r (δ ^ i).val := by rw [Units.val_pow_eq_pow_val, map_pow, hδ, hi]
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hi', ← map_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, map_one, one_mul, hδ]

end Langlands.BaseChange
