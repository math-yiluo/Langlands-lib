import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # The unshifted Cartan projection in ordered PBW coordinates -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.UniversalEnveloping
open scoped BigOperators

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (B : SortedWeightBasis H X)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "S" => SymmetricAlgebra ℂ H
local notation "d" => realWeight B.w X

/-- Projection to the Cartan subalgebra along the nonzero root spaces. -/
def cartanLieProjection : L →ₗ[ℂ] H :=
  B.b.constr ℂ fun i => if hi : d i = 0 then ⟨B.b i, (B.zero i hi).1⟩ else 0

theorem cartanLieProjection_basis_zero_weight {i : Fin B.n} (hi : d i = 0) :
    B.cartanLieProjection (B.b i) = ⟨B.b i, (B.zero i hi).1⟩ := by
  rw [cartanLieProjection, Module.Basis.constr_basis, dite_eq_left hi]

theorem cartanLieProjection_basis_nonzero_weight {i : Fin B.n} (hi : d i ≠ 0) :
    B.cartanLieProjection (B.b i) = 0 := by
  rw [cartanLieProjection, Module.Basis.constr_basis, dite_eq_right hi]

theorem cartanLieProjection_self (hab : IsLieAbelian H) (h : H) :
    B.cartanLieProjection (h : L) = h := by
  apply Subtype.ext
  let π := H.toSubmodule.subtype.comp B.cartanLieProjection
  change π (h : L) = (h : L)
  calc
    π (h : L) = ∑ i, B.b.repr (h : L) i • π (B.b i) := by
      simpa only [map_sum, map_smul] using (congrArg π (B.b.sum_repr (h : L))).symm
    _ = ∑ i, B.b.repr (h : L) i • B.b i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : d i = 0
      · simp only [π, LinearMap.comp_apply, cartanLieProjection_basis_zero_weight B hi]
        rfl
      · have hwi : B.w i ≠ 0 := fun hw => hi ((B.realWeight_eq_zero_iff i).mpr hw)
        rw [B.repr_eq_zero_of_mem hab h.property i hwi, zero_smul, zero_smul]
    _ = (h : L) := B.b.sum_repr _

theorem cartanLieProjection_eq_zero_of_weightSpace {ψ : H → ℂ} (hψ : ψ ≠ 0)
    {x : L} (hx : x ∈ weightSpace L ψ) : B.cartanLieProjection x = 0 := by
  rw [← B.b.sum_repr x, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hi : B.b.repr x i = 0
  · rw [hi, zero_smul]
  · have hwi := weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hx hi
    have hd : d i ≠ 0 := fun hd => hψ (hwi ▸ (B.realWeight_eq_zero_iff i).mp hd)
    rw [B.cartanLieProjection_basis_nonzero_weight hd, smul_zero]

/-- The linear projection from ordered PBW monomials to Cartan polynomials. A monomial
with a root letter projects to zero. -/
def cartanPBWProjection : U →ₗ[ℂ] S :=
  (orderedPBWBasisOf B.b).constr ℂ
    fun e => ∏ i, SymmetricAlgebra.ι ℂ H (B.cartanLieProjection (B.b i)) ^ e i

theorem cartanPBWProjection_monomial (e : Fin B.n → ℕ) :
    B.cartanPBWProjection (orderedPBWMonomial B.b e) =
      ∏ i, SymmetricAlgebra.ι ℂ H (B.cartanLieProjection (B.b i)) ^ e i := by
  rw [← orderedPBWBasisOf_apply, cartanPBWProjection, Module.Basis.constr_basis]

private theorem vermaProjection_eq_algebraMap_eval (lam : H →ₗ[ℂ] ℂ)
    (u : U) (hu : ∀ h : H, commutatorMap (h : L) u = 0) :
    vermaProjection B.b B.w X (B.param lam) u =
      algebraMap ℂ U (SymmetricAlgebra.lift lam (B.cartanPBWProjection u)) := by
  let b := orderedPBWBasisOf B.b
  have hu' (h : H) : commutatorMap (h : L) u = (0 : H → ℂ) h • u := by simp [hu]
  have h (e : Fin B.n → ℕ) (he : e ∈ (b.repr u).support) :
      vermaProjection B.b B.w X (B.param lam) (b e) =
        algebraMap ℂ U (SymmetricAlgebra.lift lam (B.cartanPBWProjection (b e))) := by
    rw [orderedPBWBasisOf_apply, B.cartanPBWProjection_monomial, map_prod]
    by_cases hpos : ∃ i, e i ≠ 0 ∧ 0 < d i
    · rw [vermaProjection_monomial, vermaProjectionValue, ite_eq_left hpos]
      obtain ⟨i, hi, hdi⟩ := hpos
      have hzero : (∏ j, SymmetricAlgebra.lift lam
          (SymmetricAlgebra.ι ℂ H (B.cartanLieProjection (B.b j)) ^ e j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [B.cartanLieProjection_basis_nonzero_weight (ne_of_gt hdi), map_zero, zero_pow hi]
      rw [hzero, map_zero]
    · have hsum : ∑ i, (e i : ℝ) * d i = 0 := by
        rw [← realWeight_sum, monomialRootWeight_eq_of_mem_support B.b B.w B.lie_eq u 0 hu' e he]
        rfl
      have hcartan := weight_eq_zero_of_sum_eq_zero_real d e hsum hpos
      rw [vermaProjection_monomial_eq B.b B.w X _ e hcartan]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hd : d i = 0
      · rw [ite_eq_left hd, map_pow, SymmetricAlgebra.lift_ι_apply,
          B.cartanLieProjection_basis_zero_weight hd, param, dite_eq_left (B.zero i hd).1]
      · have hi : e i = 0 := by
          by_contra hei
          exact hd (hcartan i hei)
        simp [hd, hi]
  rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hmap (c t : ℂ) : algebraMap ℂ U (c • t) = c • algebraMap ℂ U t :=
    (Algebra.linearMap ℂ U).map_smul c t
  rw [hmap, h e he]

/-- Evaluating the Cartan projection of a Cartan-invariant element gives its scalar
congruence modulo the mirror Verma right ideal. -/
theorem sub_eval_cartanPBWProjection_mem_vermaIdeal (hab : IsLieAbelian H)
    (lam : H →ₗ[ℂ] ℂ) (u : U) (hu : ∀ h : H, commutatorMap (h : L) u = 0) :
    u - algebraMap ℂ U (SymmetricAlgebra.lift lam (B.cartanPBWProjection u)) ∈
      vermaIdeal H X lam := by
  rw [← B.vermaProjection_eq_algebraMap_eval lam u hu, ← B.basisVermaIdeal_eq hab]
  exact sub_vermaProjection_mem B.b B.w B.lie_eq X _ B.zero B.antitone u

end Langlands.Algebra.HarishChandra.SortedWeightBasis
