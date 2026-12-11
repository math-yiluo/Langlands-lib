import Langlands.Algebra.HarishChandra.BorelIndependence
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # The shifted projection onto the Cartan symmetric algebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.HarishChandra

open LieModule Langlands.Algebra.UniversalEnveloping

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

namespace WeightBasis

variable (B B' : WeightBasis H)

theorem rho_eq (X : H) : B.rho X = B'.rho X := by
  classical
  let positive (C : WeightBasis H) :=
    Finset.univ.filter (fun a => 0 < (C.w a X).re)
  have hsum (C : WeightBasis H) :
      ∑ a ∈ (positive C).image C.w, a = ∑ a ∈ positive C, C.w a := by
    rw [Finset.sum_image]
    intro a ha b _ hab
    exact C.line a b (C.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne') hab
  have hle (C D : WeightBasis H) : (positive C).image C.w ⊆ (positive D).image D.w := by
    intro α hα
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨b, hb⟩ := D.exists_index (C.weightSpace_ne_bot a)
    have hb' : D.w b = C.w a := LinearMap.coe_injective hb
    exact Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb']; exact (Finset.mem_filter.mp ha).2⟩, hb'⟩
  unfold rho
  change (2 : ℂ)⁻¹ • (∑ a ∈ positive B, B.w a) =
    (2 : ℂ)⁻¹ • (∑ a ∈ positive B', B'.w a)
  rw [← hsum, ← hsum, Finset.Subset.antisymm (hle B B') (hle B' B)]

end WeightBasis

namespace SortedWeightBasis

variable {X : H} (B : SortedWeightBasis H X)

/-- Projection onto the Cartan along the root vectors in the basis. -/
def cartanProjection : L →ₗ[ℂ] H := by
  classical
  exact B.b.constr ℂ fun i => if h : B.b i ∈ H then ⟨B.b i, h⟩ else 0

open scoped Classical in
theorem cartanProjection_basis (i : Fin B.n) :
    B.cartanProjection (B.b i) = if h : B.b i ∈ H then ⟨B.b i, h⟩ else 0 := by
  classical
  exact B.b.constr_basis ℂ _ i

theorem cartanProjection_apply_of_mem_weightSpace (hab : IsLieAbelian H) {χ : H → ℂ} {x : L}
    (hx : x ∈ weightSpace L χ) (hχ : χ ≠ 0) : B.cartanProjection x = 0 := by
  classical
  have hnot (i : Fin B.n) (hi : B.b.repr x i ≠ 0) : B.b i ∉ H := by
    intro hh
    have hwi := weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hx hi
    have hxi : B.w i = 0 := by
      by_contra hn
      have h := B.repr_eq_zero_of_mem hab hh i hn
      simp [Module.Basis.repr_self] at h
    exact hχ (hwi.symm.trans hxi)
  rw [← B.b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, B.cartanProjection_basis,
    dite_eq_right (hnot i (Finsupp.mem_support_iff.mp hi)), smul_zero]

theorem cartanProjection_apply_coe (hab : IsLieAbelian H) (h : H) :
    B.cartanProjection (h : L) = h := by
  classical
  apply Subtype.ext
  have hmap : H.toSubmodule.subtype.comp B.cartanProjection (h : L) = (h : L) := by
    rw [← B.b.linearCombination_repr (h : L), Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hz : B.w i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (B.repr_eq_zero_of_mem hab h.2 i hne)
    have hm := (B.zero i ((B.realWeight_eq_zero_iff i).mpr hz)).1
    rw [map_smul, LinearMap.comp_apply, B.cartanProjection_basis, dite_eq_left hm]
    rfl
  exact hmap

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "S" => SymmetricAlgebra ℂ H

/-- The polynomial obtained by projecting an ordered enveloping monomial onto
the Cartan and translating each surviving letter by the linear form `ρ`. -/
def shiftedProjection (ρ : H →ₗ[ℂ] ℂ) : U →ₗ[ℂ] S :=
  (orderedPBWBasisOf B.b).constr ℂ fun e =>
    ∏ i, (SymmetricAlgebra.ι ℂ H (B.cartanProjection (B.b i)) +
      algebraMap ℂ S (ρ (B.cartanProjection (B.b i)))) ^ e i

theorem shiftedProjection_monomial (ρ : H →ₗ[ℂ] ℂ) (e : Fin B.n → ℕ) :
    B.shiftedProjection ρ (orderedPBWMonomial B.b e) =
      ∏ i, (SymmetricAlgebra.ι ℂ H (B.cartanProjection (B.b i)) +
        algebraMap ℂ S (ρ (B.cartanProjection (B.b i)))) ^ e i := by
  rw [← orderedPBWBasisOf_apply, shiftedProjection, Module.Basis.constr_basis]

variable (hC : IsSplitCartan H)

include hC in
theorem sub_eval_shiftedProjection_mem (ρ Λ : H →ₗ[ℂ] ℂ)
    (z : Subalgebra.center ℂ U) :
    z.val - algebraMap ℂ U (SymmetricAlgebra.lift Λ (B.shiftedProjection ρ z.val)) ∈
      vermaIdeal H X (Λ + ρ) := by
  classical
  let _ : IsLieAbelian H := hC.isLieAbelian
  have heval :
      vermaProjection B.b B.w X (B.param (Λ + ρ)) z.val =
        algebraMap ℂ U (SymmetricAlgebra.lift Λ (B.shiftedProjection ρ z.val)) := by
    change _ = Algebra.ofId ℂ U (SymmetricAlgebra.lift Λ (B.shiftedProjection ρ z.val))
    have hcomm (h : H) : commutatorMap (h : L) z.val = 0 :=
      commutatorMap_eq_zero_of_mem_center z.2 _
    conv_lhs =>
      rw [← (orderedPBWBasisOf B.b).linearCombination_repr z.val]
    conv_rhs =>
      rw [← (orderedPBWBasisOf B.b).linearCombination_repr z.val]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun e he =>
      congrArg (fun u : U => ((orderedPBWBasisOf B.b).repr z.val e) • u) ?_
    rw [orderedPBWBasisOf_apply, B.shiftedProjection_monomial]
    by_cases hpos : ∃ i, e i ≠ 0 ∧ 0 < realWeight B.w X i
    · obtain ⟨i, hi, hwi⟩ := hpos
      have hn : B.w i ≠ 0 := fun h => hwi.ne' ((B.realWeight_eq_zero_iff i).mpr h)
      have hπ := B.cartanProjection_apply_of_mem_weightSpace hC.isLieAbelian (B.mem i) hn
      have hp : (∏ j, (SymmetricAlgebra.ι ℂ H (B.cartanProjection (B.b j)) +
            algebraMap ℂ S (ρ (B.cartanProjection (B.b j)))) ^ e j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hπ, hi]
      rw [hp, map_zero, map_zero, vermaProjection_monomial, vermaProjectionValue,
        ite_eq_left ⟨i, hi, hwi⟩]
    · have hsum : ∑ i, (e i : ℝ) * realWeight B.w X i = 0 := by
        rw [← realWeight_sum,
          monomialRootWeight_eq_of_mem_support B.b B.w B.lie_eq z.val 0
            (fun h => by rw [hcomm, Pi.zero_apply, zero_smul]) e he]
        rfl
      have hz := weight_eq_zero_of_sum_eq_zero_real (realWeight B.w X) e hsum hpos
      rw [vermaProjection_monomial_eq B.b B.w X _ e hz, map_prod (SymmetricAlgebra.lift Λ)]
      change Algebra.ofId ℂ U _ = Algebra.ofId ℂ U _
      apply congrArg (Algebra.ofId ℂ U)
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : e i = 0
      · simp [hi]
      · have hB := (B.zero i (hz i hi)).1
        simp [hz i hi, B.cartanProjection_basis, hB, SortedWeightBasis.param,
          add_comm]
  rw [← heval, ← B.basisVermaIdeal_eq hC.isLieAbelian]
  exact sub_vermaProjection_mem B.b B.w B.lie_eq X _ B.zero B.antitone z.val

end SortedWeightBasis

end Langlands.Algebra.HarishChandra
