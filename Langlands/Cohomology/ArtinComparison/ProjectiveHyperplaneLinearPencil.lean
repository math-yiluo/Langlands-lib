import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Eventual vanishing for a commuting pencil of linear maps -/

open Filter

namespace Langlands.Cohomology.ArtinComparison

universe u

/-- In a sequence of finite-dimensional vector spaces over an algebraically closed field,
let `s` and `t` commute in consecutive degrees. If `s` and every `t − a • s` are eventually
surjective, the sequence is eventually zero. -/
def ProjectiveHyperplaneLinearPencilStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (V : ℕ → ModuleCat.{u} K)
    (s t : ∀ m : ℕ, V m →ₗ[K] V (m + 1)),
    (∀ m, Module.Finite K (V m)) →
    (∀ m, (t (m + 1)).comp (s m) = (s (m + 1)).comp (t m)) →
    (∀ᶠ m in atTop, Function.Surjective (s m)) →
    (∀ a : K, ∀ᶠ m in atTop, Function.Surjective (t m - a • s m)) →
    ∀ᶠ m in atTop, Subsingleton (V m)

/-- On the stable tail, an eigenvector of `s⁻¹ ∘ t` gives a nonzero kernel vector
for one member of the pencil. The maps `s` propagate this vector to every later degree. -/
theorem projectiveHyperplaneLinearPencil : ProjectiveHyperplaneLinearPencilStatement.{u} := by
  intro K _ _ V s t hFinite hComm hSurj hPencil
  let finite (m : ℕ) : Module.Finite K (V m) := hFinite m
  let dim (m : ℕ) := Module.finrank K (V m)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hSurj
  have hAnti : Antitone (fun m => dim (N + m)) :=
    antitone_nat_of_succ_le fun m =>
      LinearMap.finrank_le_finrank_of_surjective (hN (N + m) (Nat.le_add_right N m))
  obtain ⟨r, hr⟩ := WellFoundedLT.antitone_chain_condition hAnti
  have hConst (m : ℕ) (hm : N + r ≤ m) : dim (N + r) = dim m := by
    have hNm : N ≤ m := (Nat.le_add_right N r).trans hm
    simpa [Nat.add_sub_of_le hNm] using hr (m - N) (by omega)
  have hSame (m : ℕ) (hm : N + r ≤ m) : dim m = dim (m + 1) :=
    (hConst m hm).symm.trans (hConst (m + 1) (hm.trans (Nat.le_succ m)))
  have hBij (m : ℕ) (hm : N + r ≤ m) : Function.Bijective (s m) :=
    OrzechProperty.bijective_of_surjective_of_finrank_le (s m)
      (hN m ((Nat.le_add_right N r).trans hm)) (hSame m hm).le
  refine eventually_atTop.2 ⟨N + r, fun m hm => ?_⟩
  by_contra h
  have : Nontrivial (V m) := not_subsingleton_iff_nontrivial.mp h
  let e := LinearEquiv.ofBijective (s m) (hBij m hm)
  let f : Module.End K (V m) := e.symm.toLinearMap.comp (t m)
  obtain ⟨a, ha⟩ := f.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hvEq : t m v = a • s m v := by
    simpa [f, e] using congrArg e hv.apply_eq_smul
  have hKernel (j : ℕ) (hj : m ≤ j) :
      ∃ w : V j, w ≠ 0 ∧ t j w = a • s j w := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨v, hv.2, hvEq⟩
    | succ j hj ih =>
      obtain ⟨w, hw, hEq⟩ := ih
      refine ⟨s j w, ?_, ?_⟩
      · intro hz
        exact hw ((hBij j (hm.trans hj)).1 (hz.trans (map_zero (s j)).symm))
      · rw [← LinearMap.comp_apply, hComm j, LinearMap.comp_apply, hEq, map_smul]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hPencil a)
  let j := max m M
  have hj : N + r ≤ j := hm.trans (le_max_left m M)
  obtain ⟨w, hw, hEq⟩ := hKernel j (le_max_left m M)
  have hInj := (OrzechProperty.bijective_of_surjective_of_finrank_le (t j - a • s j)
    (hM j (le_max_right m M)) (hSame j hj).le).1
  apply hw (hInj ?_)
  simp [hEq]

end Langlands.Cohomology.ArtinComparison
