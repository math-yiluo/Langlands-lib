import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Inverse weights of a cyclic eigenbasis -/

noncomputable section
set_option autoImplicit false

universe u v w

open Module

namespace Langlands.Representation

/-- A basis on which the indicated powers of `ζ` cancel the action of `f`. -/
structure CyclicEigenbasis {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (ι : Type w) (f : V →ₗ[K] V) (ζ : K) (e : ℕ) where
  basis : Basis ι K V
  weight : ι → Fin e
  eigen : ∀ i, f (basis i) = (ζ ^ (weight i).val)⁻¹ • basis i

namespace CyclicEigenbasis

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {ι : Type w} [Fintype ι] {f : V →ₗ[K] V} {ζ : K} {e : ℕ}
  (b : CyclicEigenbasis ι f ζ e)

/-- Choose a cyclic eigenbasis with the same indexing as an arbitrary basis. -/
theorem nonempty [IsAlgClosed K] (d : Basis ι K V) (hζ : IsPrimitiveRoot ζ e)
    (he : (e : K) ≠ 0) (hf : f ^ e = 1) : Nonempty (CyclicEigenbasis ι f ζ e) := by
  classical
  let _ : NeZero e := ⟨fun h => he (by rw [h, Nat.cast_zero])⟩
  let _ := Module.Finite.of_basis d
  have hsem : End.IsSemisimple f := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 he one_ne_zero).squarefree ?_
    simp [hf]
  let s := {x : V | ∃ μ : K, f x = μ • x}
  have hs : ⊤ ≤ Submodule.span K s := by
    rw [← hsem.iSup_eigenspace_eq_top]
    refine iSup_le fun μ x hx => Submodule.subset_span ?_
    exact ⟨μ, End.mem_eigenspace_iff.mp hx⟩
  obtain ⟨t, ht, hspan, hi⟩ := exists_linearIndependent K s
  have htop : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : t → V)) := by
    rw [Subtype.range_val, hspan]
    exact hs
  let a := Basis.mk hi htop
  let c := a.reindex (a.indexEquiv d)
  have heig (i : ι) : ∃ j : Fin e, f (c i) = (ζ ^ j.val)⁻¹ • c i := by
    have hm : c i ∈ s := by
      apply ht
      simp only [c, a, Basis.reindex_apply, Basis.mk_apply]
      exact Subtype.property _
    obtain ⟨μ, hμ⟩ := hm
    have hp (n : ℕ) : (f ^ n) (c i) = μ ^ n • c i := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hμ, smul_smul, pow_succ]
    have hpow : μ ^ e = 1 := by
      apply smul_left_injective K (c.ne_zero i)
      change μ ^ e • c i = (1 : K) • c i
      rw [← hp, hf, Module.End.one_apply, one_smul]
    obtain ⟨j, hj, hζj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := μ⁻¹) (by rw [inv_pow, hpow, inv_one])
    exact ⟨⟨j, hj⟩, by simpa only [hζj, inv_inv] using hμ⟩
  choose weight hweight using heig
  exact ⟨⟨c, weight, hweight⟩⟩

/-- Indices on which the generator acts with a nontrivial character for primitive `ζ`. -/
def moving : Finset ι := Finset.univ.filter fun i => (b.weight i).val ≠ 0

omit [Fintype ι] in
theorem coord_apply (i : ι) (x : V) :
    b.basis.coord i (f x) = (ζ ^ (b.weight i).val)⁻¹ * b.basis.coord i x := by
  classical
  have H : (b.basis.coord i).comp f = (ζ ^ (b.weight i).val)⁻¹ • b.basis.coord i := by
    apply b.basis.ext
    intro j
    rw [LinearMap.comp_apply, b.eigen, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self_apply]
    split
    · subst j; rfl
    · simp
  exact LinearMap.congr_fun H x

/-- The nonzero weights count the codimension of the fixed subspace. -/
theorem card_moving (hζ : IsPrimitiveRoot ζ e) :
    b.moving.card = finrank K V - finrank K f.fixedSubmodule := by
  classical
  let s := Finset.univ.filter fun i => (b.weight i).val = 0
  let v : s → V := fun i => b.basis i.val
  have hs : f.fixedSubmodule = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · intro x hx
      rw [← b.basis.sum_repr x]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : (b.weight i).val = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
      · have hc : b.basis.coord i x = 0 := by
          by_contra hn
          have h := b.coord_apply i x
          rw [LinearMap.mem_fixedSubmodule_iff.mp hx] at h
          have h1 := inv_eq_one.mp (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm))
          exact hi (hζ.pow_inj (b.weight i).isLt (Nat.zero_le _ |>.trans_lt (b.weight i).isLt)
            (h1.trans (pow_zero ζ).symm))
        rw [Basis.coord_apply] at hc
        rw [hc, zero_smul]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (b.basis i.val) = b.basis i.val
      rw [b.eigen, (Finset.mem_filter.mp i.property).2, pow_zero, inv_one, one_smul]
  have hv : LinearIndependent K v := b.basis.linearIndependent.comp _ Subtype.val_injective
  rw [hs, finrank_span_eq_card hv, Fintype.card_coe, finrank_eq_card_basis b.basis]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => (b.weight i).val = 0)
  change s.card + b.moving.card = Fintype.card ι at h
  omega

omit [Fintype ι] in
private theorem paired_weights (hζ : IsPrimitiveRoot ζ e)
    (B : V ≃ₗ[K] Dual K V) (hB : ∀ x y, B (f x) (f y) = B x y)
    (i j : ι) (hij : B (b.basis i) (b.basis j) ≠ 0) :
    (b.weight i).val + (b.weight j).val = if (b.weight i).val ≠ 0 then e else 0 := by
  have h := hB (b.basis i) (b.basis j)
  rw [b.eigen, b.eigen, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, ← pow_add] at h
  have hd := (hζ.pow_eq_one_iff_dvd _).mp (inv_eq_one.mp
    (mul_right_cancel₀ hij (h.trans (one_mul _).symm)))
  have hi := (b.weight i).isLt
  have hj := (b.weight j).isLt
  split
  · rename_i hne
    have hle := Nat.le_of_dvd (by omega) hd
    by_contra hne'
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd (dvd_refl e))
    omega
  · by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- A perfect invariant pairing matches each nonzero weight with its complement. -/
theorem twice_sum_weight (hζ : IsPrimitiveRoot ζ e) (B : V ≃ₗ[K] Dual K V)
    (hB : ∀ x y, B (f x) (f y) = B x y) :
    2 * ∑ i, (b.weight i).val = e * b.moving.card := by
  classical
  have hd := (B.isUnit_det b.basis b.basis.dualBasis).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hpair (i : ι) : B (b.basis i) (b.basis (σ i)) ≠ 0 := by
    have h := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ)) i (Finset.mem_univ i)
    simpa only [LinearMap.toMatrix_apply, Basis.dualBasis_repr, LinearEquiv.coe_coe] using h
  rw [two_mul]
  calc
    _ = ∑ i, ((b.weight i).val + (b.weight (σ i)).val) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => (b.weight i).val)]
    _ = ∑ i, if (b.weight i).val ≠ 0 then e else 0 :=
      Finset.sum_congr rfl fun i _ => b.paired_weights hζ B hB _ _ (hpair i)
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl

/-- Multiplying row `i` by the power of a uniformizer that cancels its character
contributes the fixed-space codimension to the squared determinant over the base. -/
theorem det_scaled_sq (hζ : IsPrimitiveRoot ζ e) (B : V ≃ₗ[K] Dual K V)
    (hB : ∀ x y, B (f x) (f y) = B x y) {S : Type*} [CommRing S] [DecidableEq ι]
    (u : S) (A : Matrix ι ι S) :
    (Matrix.of fun i j => u ^ (b.weight i).val * A i j).det ^ 2 =
      (u ^ e) ^ (finrank K V - finrank K f.fixedSubmodule) * A.det ^ 2 := by
  have h : (Matrix.of fun i j => u ^ (b.weight i).val * A i j) =
      Matrix.diagonal (fun i => u ^ (b.weight i).val) * A := by
    ext; rw [Matrix.of_apply, Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_pow, Finset.prod_pow_eq_pow_sum,
    ← pow_mul, Nat.mul_comm _ 2, b.twice_sum_weight hζ B hB, b.card_moving hζ, pow_mul]

end CyclicEigenbasis
end Langlands.Representation
