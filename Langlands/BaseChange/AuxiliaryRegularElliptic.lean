import Langlands.JacquetLanglands.RegularElliptic
import Langlands.BaseChange.AuxiliaryFiniteFieldResidue
import Langlands.BaseChange.AuxiliaryLocalRigidity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Regular elliptic elements with a generating residue

A matrix over a finite field of maximal multiplicative order `q^N - 1` has an irreducible
characteristic polynomial. An integral matrix over a nonarchimedean local field whose residue
has an irreducible characteristic polynomial has an irreducible characteristic polynomial
(Gauss's lemma), and so has every nonzero scalar multiple of it. In characteristic zero, such
elements are regular elliptic. This gives the regular ellipticity of the supports of the
auxiliary tests of this construction, which follows Henniart–Herb, *Automorphic induction for
GL(n)*, Appendix A.1–A.2 (printed pp. 185–186).
-/

noncomputable section

open Polynomial ValuativeRel

namespace Langlands.BaseChange.ResidueRigidity

section Scaling

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of a scalar multiple. -/
theorem charpoly_smul {z : K} (hz : z ≠ 0) (A : Matrix n n K) :
    (z • A).charpoly = C (z ^ Fintype.card n) * A.charpoly.comp (C z⁻¹ * X) := by
  have hzC : C z * C z⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hz, C_1]
  have hm : Matrix.charmatrix (z • A) =
      (C z : K[X]) • (Matrix.charmatrix A).map (fun p => p.comp (C z⁻¹ * X)) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        sub_comp, X_comp, C_comp, C_mul]
      linear_combination (-X) * hzC
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, neg_comp, C_comp, C_mul, mul_neg]
  rw [Matrix.charpoly, hm, Matrix.det_smul, ← C_pow, Matrix.charpoly]
  congr 1
  exact (RingHom.map_det (Polynomial.compRingHom (C z⁻¹ * X)) (Matrix.charmatrix A)).symm

/-- Irreducibility of the characteristic polynomial is preserved by nonzero scalars. -/
theorem irreducible_charpoly_smul {z : K} (hz : z ≠ 0) {A : Matrix n n K}
    (hA : Irreducible A.charpoly) : Irreducible (z • A).charpoly := by
  rw [charpoly_smul hz]
  have : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
  have h1 : Irreducible (A.charpoly.comp (C z⁻¹ * X)) := by
    have := (MulEquiv.irreducible_iff (algEquivCMulXAddC z⁻¹ 0).toMulEquiv).2 hA
    rw [comp_eq_aeval]
    simpa using this
  exact (irreducible_isUnit_mul (isUnit_C.2 (pow_ne_zero _ hz).isUnit)).2 h1

end Scaling

section FiniteField

variable {k : Type*} [Field k] [Fintype k] {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix of maximal multiplicative order has an irreducible characteristic polynomial. -/
theorem irreducible_charpoly_of_orderOf (hn : 0 < Fintype.card n) {A : Matrix n n k}
    (hA : orderOf A = Fintype.card k ^ Fintype.card n - 1) : Irreducible A.charpoly := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  obtain ⟨hfin, hpow⟩ := finrank_adjoin_eq_and_eq_pow hn hA
  have hQ0 := orderOf_ne_zero hn hA
  have hAu : IsUnit A := isUnit_of_pow_eq_one_of_ne_zero hQ0 (pow_orderOf_eq_one A)
  have hmon := Matrix.charpoly_monic A
  have hdeg := Matrix.charpoly_natDegree_eq_dim A
  refine ⟨not_isUnit_of_natDegree_pos _ (by omega), fun f g hfg => ?_⟩
  -- a factor annihilating `A` has degree at least `N`
  have hkey : ∀ p : k[X], p ≠ 0 → aeval A p = 0 → Fintype.card n ≤ p.natDegree := by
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
  -- `k[A]` has no zero divisors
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
    obtain ⟨i, hi⟩ := hpow _ hfm hfA
    have hgA : aeval A g = 0 := by
      have hu : IsUnit (aeval A f) := hi ▸ hAu.pow i
      exact (hu.mul_right_eq_zero).1 hCH
    have := hkey g hg0 hgA
    left
    have hf : f.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hf
    obtain ⟨c, rfl⟩ := hf
    have hc : c ≠ 0 := fun h => hf0 (by rw [h, C_0])
    exact isUnit_C.2 hc.isUnit

end FiniteField

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Gauss's lemma: an integral matrix whose residue has an irreducible characteristic
polynomial has an irreducible characteristic polynomial. -/
theorem irreducible_charpoly_of_residue {h : Matrix n n 𝒪[K]}
    (hh : Irreducible (h.map (IsLocalRing.residue 𝒪[K])).charpoly) :
    Irreducible (h.map 𝒪[K].subtype).charpoly := by
  have hmon := Matrix.charpoly_monic h
  have h1 : Irreducible h.charpoly :=
    hmon.irreducible_of_irreducible_map (IsLocalRing.residue 𝒪[K]) _
      (by rw [← Matrix.charpoly_map]; exact hh)
  rw [Matrix.charpoly_map]
  exact (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).1 h1

/-- **Regular ellipticity.** In characteristic zero, a nonzero scalar multiple of an integral
matrix whose residue has an irreducible characteristic polynomial is regular elliptic. -/
theorem isRegularElliptic_of_residue [CharZero K] {N : ℕ} {g : GeneralLinear N K}
    {h : Matrix (Fin N) (Fin N) 𝒪[K]} {z : K} (hz : z ≠ 0)
    (hg : (g : Matrix (Fin N) (Fin N) K) = z • h.map 𝒪[K].subtype)
    (hh : Irreducible (h.map (IsLocalRing.residue 𝒪[K])).charpoly) :
    JacquetLanglands.IsRegularElliptic g := by
  have hirr : Irreducible (g : Matrix (Fin N) (Fin N) K).charpoly := by
    rw [hg]
    exact irreducible_charpoly_smul hz (irreducible_charpoly_of_residue hh)
  exact ⟨hirr.separable, hirr⟩

end LocalField

end Langlands.BaseChange.ResidueRigidity
