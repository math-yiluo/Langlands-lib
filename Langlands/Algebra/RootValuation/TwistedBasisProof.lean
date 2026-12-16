import Langlands.Algebra.RootValuation.TwistedBasis
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! # A basis and power series coordinates for twisted arcs -/

namespace Langlands.RootValuation

open Module AffineJet

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

/-- The rotation and the linear action cancel on a coefficient of degree `j`. -/
theorem mem_weightSpace_iff {v : V} {j : ℕ} :
    v ∈ weightSpace w ζ j ↔ ζ ^ j • w v = v := by
  simp only [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe, LinearMap.id_apply, sub_eq_zero]

open Polynomial in
/-- To contain the kernel of a product of distinct linear factors it suffices to
contain the kernel of each factor. -/
private theorem ker_aeval_prod_le (f : Module.End k V) (S : Submodule k V) (s : Finset k)
    (hs : ∀ a ∈ s, LinearMap.ker (aeval f (X - C a)) ≤ S) :
    LinearMap.ker (aeval f (∏ a ∈ s, (X - C a))) ≤ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    change LinearMap.ker (LinearMap.id : V →ₗ[k] V) ≤ S
    simp
  | @insert a s ha ih =>
    have hc : IsCoprime (X - C a) (∏ b ∈ s, (X - C b)) := by
      refine IsCoprime.prod_right fun b hb => isCoprime_X_sub_C_of_isUnit_sub ?_
      exact (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb ha).symm).isUnit
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hc]
    exact sup_le (hs a (Finset.mem_insert_self ..))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

open Polynomial in
/-- Factoring the annihilator of `w` shows that the weight spaces span. -/
theorem span_weightSpace_eq_top (hℓ : 0 < ℓ) (hζ : IsPrimitiveRoot ζ ℓ) (hw : w ^ ℓ = 1) :
    Submodule.span k {v | ∃ s : Fin ℓ, v ∈ weightSpace w ζ s.val} = ⊤ := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hp : (w.toLinearMap : Module.End k V) ^ ℓ = 1 := by
    ext v
    rw [Module.End.pow_apply, LinearEquiv.coe_coe, ← LinearEquiv.pow_apply, hw]
    rfl
  have hk : LinearMap.ker (aeval w.toLinearMap (X ^ ℓ - 1 : k[X])) = ⊤ := by
    rw [map_sub, map_pow, aeval_X, hp, map_one, sub_self, LinearMap.ker_zero]
  apply top_unique
  rw [← hk, X_pow_sub_one_eq_prod hℓ hζ]
  apply ker_aeval_prod_le
  intro a ha v hv
  obtain ⟨s, hs, rfl⟩ := hζ.inv.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hℓ 1).mp ha)
  simp only [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    LinearEquiv.coe_coe, Module.algebraMap_end_apply, sub_eq_zero, inv_pow] at hv
  refine Submodule.subset_span ⟨⟨s, hs⟩, mem_weightSpace_iff.mpr ?_⟩
  exact (eq_inv_smul_iff₀ (pow_ne_zero s (hζ.ne_zero hℓ.ne'))).mp hv

namespace TwistedBasis

/-- Extract a basis from the weight spaces and reindex it by the given dimension. -/
theorem nonempty [FiniteDimensional k V] (hℓ : 0 < ℓ) (hζ : IsPrimitiveRoot ζ ℓ)
    (hw : w ^ ℓ = 1) (hn : finrank k V = n) : Nonempty (TwistedBasis w ζ ℓ n) := by
  have hs := (span_weightSpace_eq_top hℓ hζ hw).ge
  let b := Basis.ofSpan hs
  let e := b.indexEquiv (finBasisOfFinrankEq k V hn)
  have h (i : Fin n) : ∃ s : Fin ℓ, b.reindex e i ∈ weightSpace w ζ s.val := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs ⟨_, rfl⟩
  choose shift heigen using h
  exact ⟨⟨hℓ, hζ, b.reindex e, shift, heigen⟩⟩

variable (E : TwistedBasis w ζ ℓ n)

/-- In the twisted basis `w` is diagonal with inverse powers of `ζ`. -/
theorem map_basis (i : Fin n) :
    w (E.basis i) = (ζ ^ (E.shift i).val)⁻¹ • E.basis i := by
  exact (eq_inv_smul_iff₀ (pow_ne_zero _ (E.primitive.ne_zero E.period_pos.ne'))).mpr
    (mem_weightSpace_iff.mp (E.eigen i))

/-- The action on each basis coordinate has the corresponding diagonal entry. -/
theorem repr_map (v : V) (i : Fin n) :
    E.basis.repr (w v) i = (ζ ^ (E.shift i).val)⁻¹ * E.basis.repr v i := by
  have h : (E.basis.coord i).comp w.toLinearMap =
      (ζ ^ (E.shift i).val)⁻¹ • E.basis.coord i := by
    apply E.basis.ext
    intro t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E.map_basis, map_smul,
      LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self_apply]
    split
    · subst t; rfl
    · simp
  exact LinearMap.congr_fun h v

/-- The weight space consists exactly of vectors supported on the matching shifts. -/
theorem mem_weightSpace_iff_repr {v : V} {j : ℕ} :
    v ∈ weightSpace w ζ j ↔ ∀ i, (E.shift i).val ≠ j % ℓ → E.basis.repr v i = 0 := by
  have hz (i : Fin n) : ζ ^ (E.shift i).val * E.basis.repr (w v) i = E.basis.repr v i := by
    rw [E.repr_map, mul_inv_cancel_left₀ (pow_ne_zero _ (E.primitive.ne_zero E.period_pos.ne'))]
  have hp : ζ ^ (j % ℓ) = ζ ^ j := by rw [E.primitive.eq_orderOf, pow_mod_orderOf]
  rw [mem_weightSpace_iff]
  constructor
  · intro hv i hi
    have hv' : ζ ^ j * E.basis.repr (w v) i = E.basis.repr v i := by
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using
        congrArg (fun x => E.basis.repr x i) hv
    by_cases h : E.basis.repr (w v) i = 0
    · rw [← hz i, h, mul_zero]
    · have heq : ζ ^ (E.shift i).val = ζ ^ j := mul_right_cancel₀ h ((hz i).trans hv'.symm)
      exact (hi (E.primitive.pow_inj (E.shift i).isLt (Nat.mod_lt j E.period_pos)
        (heq.trans hp.symm))).elim
  · intro hv
    apply E.basis.repr.injective
    ext i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : (E.shift i).val = j % ℓ
    · rw [← hp, ← hi, hz]
    · rw [E.repr_map, hv i hi, mul_zero, mul_zero]

/-- The basis vectors with the selected shift span precisely the given weight space. -/
theorem weightSpace_eq_span (j : ℕ) :
    weightSpace w ζ j = Submodule.span k (E.basis '' {i | (E.shift i).val = j % ℓ}) := by
  ext v
  rw [E.mem_weightSpace_iff_repr, E.basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
  exact forall_congr' fun _ => not_imp_comm

/-- A coordinate of the expanded series at an arbitrary degree in the tame parameter. -/
theorem repr_expand (x : Fin n → PowerSeries k) (j : ℕ) (i : Fin n) :
    E.basis.repr (E.expand x j) i =
      if (E.shift i).val = j % ℓ then PowerSeries.coeff (j / ℓ) (x i) else 0 := by
  let c (t : Fin n) :=
    if (E.shift t).val = j % ℓ then PowerSeries.coeff (j / ℓ) (x t) else 0
  have hx : E.expand x j = ∑ t, c t • E.basis t := by
    apply Finset.sum_congr rfl
    intro t _
    unfold c
    split <;> simp
  rw [hx]
  exact congrFun (E.basis.repr_sum_self c) i

/-- The degree `shift i + ℓ * q` recovers coefficient `q` in the `i`-th series. -/
theorem repr_expand_shift (x : Fin n → PowerSeries k) (i : Fin n) (q : ℕ) :
    E.basis.repr (E.expand x ((E.shift i).val + ℓ * q)) i = PowerSeries.coeff q (x i) := by
  rw [E.repr_expand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (E.shift i).isLt,
    ite_eq_left rfl, Nat.add_mul_div_left _ _ E.period_pos, Nat.div_eq_of_lt (E.shift i).isLt,
    zero_add]

/-- Every coefficient of an expansion has its required weight. -/
theorem expand_mem_weightSpace (x : Fin n → PowerSeries k) (j : ℕ) :
    E.expand x j ∈ weightSpace w ζ j := by
  rw [E.mem_weightSpace_iff_repr]
  intro i hi
  rw [E.repr_expand, ite_eq_right hi]

/-- A twisted arc is reconstructed by taking each coordinate along its residue class. -/
theorem expand_of_mem_twistedArcs {u : ℕ → V} (hu : u ∈ twistedArcs w ζ) :
    E.expand (fun i => PowerSeries.mk fun q => E.basis.repr (u ((E.shift i).val + ℓ * q)) i) =
      u := by
  funext j
  apply E.basis.repr.injective
  ext i
  rw [E.repr_expand]
  split
  next hi => rw [PowerSeries.coeff_mk, hi, Nat.mod_add_div]
  next hi => exact ((E.mem_weightSpace_iff_repr.mp (hu j)) i hi).symm

/-- Power series coordinates parametrize all twisted arcs. -/
theorem range_expand : Set.range E.expand = twistedArcs w ζ := by
  refine Set.ext fun u => ⟨?_, fun hu => ⟨_, E.expand_of_mem_twistedArcs hu⟩⟩
  rintro ⟨x, rfl⟩
  exact E.expand_mem_weightSpace x

/-- No base power series coefficient is lost in the expansion. -/
theorem expand_injective : Function.Injective E.expand := by
  intro x y h
  funext i
  apply PowerSeries.ext
  intro q
  rw [← E.repr_expand_shift x i q, h, E.repr_expand_shift]

/-- Keeping `N` base coefficients per series is equivalent to keeping `ℓ * N`
coefficients of the expanded arc. -/
theorem truncate_eq_iff (N : ℕ) (x y : Fin n → PowerSeries k) :
    truncate N x = truncate N y ↔ ∀ j < ℓ * N, E.expand x j = E.expand y j := by
  have hdiv (j : ℕ) : j / ℓ < N ↔ j < ℓ * N := by
    rw [Nat.div_lt_iff_lt_mul E.period_pos, Nat.mul_comm N ℓ]
  constructor
  · intro h j hj
    apply E.basis.repr.injective
    ext i
    have hc : PowerSeries.coeff (j / ℓ) (x i) = PowerSeries.coeff (j / ℓ) (y i) :=
      congrFun h (i, ⟨_, (hdiv j).mpr hj⟩)
    rw [E.repr_expand, E.repr_expand, hc]
  · intro h
    funext ⟨i, q⟩
    have hj : (E.shift i).val + ℓ * q.val < ℓ * N := by
      rw [← hdiv, Nat.add_mul_div_left _ _ E.period_pos, Nat.div_eq_of_lt (E.shift i).isLt,
        zero_add]
      exact q.isLt
    change PowerSeries.coeff q.val (x i) = PowerSeries.coeff q.val (y i)
    rw [← E.repr_expand_shift x i q.val, h _ hj, E.repr_expand_shift]

end TwistedBasis

/-- Existence, parametrization and comparison of truncations for twisted Cartan arcs. -/
theorem twistedBasis : TwistedBasisStatement := by
  intro k V _ _ _ _ w ζ ℓ n hℓ hζ hw hn
  exact ⟨TwistedBasis.nonempty hℓ hζ hw hn, fun E =>
    ⟨E.range_expand, E.expand_injective, E.truncate_eq_iff⟩⟩

end Langlands.RootValuation
