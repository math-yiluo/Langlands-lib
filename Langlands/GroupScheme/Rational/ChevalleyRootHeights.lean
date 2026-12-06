import Langlands.GroupScheme.Rational.ChevalleySystemGalois
import Langlands.LinearAlgebra.SimpleReflectionWords

/-! # Heights of sums of roots -/

noncomputable section

universe u

namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry RootPairing
open scoped BigOperators

set_option autoImplicit false

namespace SplitExistence

variable {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum J X Y}
    (b : D.Base)

/-- Height extended linearly to the integral root span. -/
def rootSpanHeight : D.rootSpan ℤ →ₗ[ℤ] ℤ :=
  b.toWeightBasisInt.constr ℤ (fun _ => 1)

theorem rootSpanHeight_simple (a : b.support) :
    rootSpanHeight b (D.rootSpanMem ℤ a) = 1 := by
  have h : b.toWeightBasisInt a = D.rootSpanMem ℤ (a : J) :=
    Subtype.ext (b.coe_toWeightBasisInt_apply a)
  rw [← h]
  exact b.toWeightBasisInt.constr_basis ℤ _ _

theorem root_eq_sum_simple_coeff (α : J) :
    ∃ c : b.support → ℤ, D.root α = ∑ a, c a • D.root a ∧
      b.height α = ∑ a, c a ∧ (b.IsPos α → ∀ a, 0 ≤ c a) := by
  classical
  obtain ⟨f, -, hf, h⟩ := b.exists_root_eq_sum_int α
  refine ⟨fun a => f a, ?_, ?_, ?_⟩
  · rw [h, b.support.sum_subtype (p := (· ∈ b.support)) (by simp)]
  · rw [b.height_eq_sum h, b.support.sum_subtype (p := (· ∈ b.support)) (by simp)]
  · intro hpos
    rcases hf with hf | hf
    · exact fun a => hf.le a
    · exfalso
      have hle : b.height α ≤ 0 := by
        rw [b.height_eq_sum h]
        exact Finset.sum_nonpos fun a _ => hf.le a
      exact (not_lt_of_ge hle) hpos

theorem rootSpanHeight_root (α : J) :
    rootSpanHeight b (D.rootSpanMem ℤ α) = b.height α := by
  obtain ⟨c, hc, hh, -⟩ := root_eq_sum_simple_coeff b α
  have h : D.rootSpanMem ℤ α = ∑ a, c a • D.rootSpanMem ℤ (a : J) := by
    apply Subtype.ext
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using hc
  rw [h, hh, map_sum]
  simp only [map_zsmul, rootSpanHeight_simple, zsmul_one, Int.cast_id]

/-- A nonzero nonnegative combination of simple roots pairs positively with a simple coroot. -/
theorem exists_positive_pairing_of_sum [Fintype J] (v : X) (c : b.support → ℤ)
    (hc : ∀ a, 0 ≤ c a) (hv : v = ∑ a, c a • D.root a) (hv₀ : v ≠ 0) :
    ∃ a : b.support, 0 < D.toLinearMap v (D.coroot a) := by
  have hmem : v ∈ D.rootSpan ℤ := by
    rw [hv]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (D.rootSpanMem ℤ (a : J)).property
  have hpos := D.rootForm_pos_of_ne_zero hmem hv₀
  by_contra! h
  have hform (a : b.support) : D.RootForm v (D.root a) ≤ 0 := by
    have hsym : D.RootForm v (D.root a) = D.RootForm (D.root a) v :=
      LinearMap.isSymm_def.mp D.rootForm_symmetric v (D.root a)
    rw [hsym]
    have he := LinearAlgebra.WeylCharacter.rootForm_root_mul_pairing (P := D) (a : J) v
    have hp := LinearAlgebra.WeylCharacter.rootForm_root_self_pos (P := D) (a : J)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (h a)]
  have hsum : D.RootForm v v = ∑ a, c a * D.RootForm v (D.root a) := by
    nth_rewrite 2 [hv]
    simp
  rw [hsum] at hpos
  exact (not_lt_of_ge (Finset.sum_nonpos fun a _ =>
    mul_nonpos_of_nonneg_of_nonpos (hc a) (hform a))) hpos

end SplitExistence

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

theorem height_rootIndexAction (σ : K ≃ₐ[k] K) (α : P.pinning.rootIndex) :
    P.pinning.base.height (P.rootIndexAction σ α) = P.pinning.base.height α := by
  classical
  obtain ⟨c, hc, hh, -⟩ := SplitExistence.root_eq_sum_simple_coeff P.pinning.base α
  have h : P.pinning.rootDatum.rootSpanMem ℤ (P.rootIndexAction σ α) =
      ∑ a, c a • P.pinning.rootDatum.rootSpanMem ℤ (P.action σ a : P.pinning.rootIndex) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
    change P.pinning.rootDatum.root (P.rootIndexAction σ α) =
      ∑ a, c a • P.pinning.rootDatum.root (P.action σ a : P.pinning.rootIndex)
    rw [← P.pinningCharacterGalois_root, hc, map_sum]
    simp only [map_zsmul, P.pinningCharacterGalois_root, P.rootIndexAction_simple]
  rw [← SplitExistence.rootSpanHeight_root, h, hh, map_sum]
  simp only [map_zsmul, SplitExistence.rootSpanHeight_simple, zsmul_one, Int.cast_id]

theorem isPos_rootIndexAction_iff (σ : K ≃ₐ[k] K) (α : P.pinning.rootIndex) :
    P.pinning.base.IsPos (P.rootIndexAction σ α) ↔ P.pinning.base.IsPos α := by
  simp only [RootPairing.Base.isPos_iff, P.height_rootIndexAction]

end GaloisCompatiblePinningData
end Langlands.GroupScheme
