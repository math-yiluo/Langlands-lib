import Langlands.Algebra.ParabolicCenterProjectionExistence
import Langlands.Algebra.ParabolicCoinvariantAction
import Langlands.Shimura.Unitary.HarrisRankOneCoinvariants

/-! # The split centralizer and its coinvariant action in the Harris pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.ParabolicCenterProjection (exists_centerProjection positiveRightIdeal)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "e" => wittConjugation (harrisWitt_indices_ne r)

/-- Take the matrix at the distinguished place and express it in Witt coordinates. -/
def harrisWittProjection : 𝔤 →ₗ⁅ℂ⁆ Mat where
  toFun X := (e).symm (X.matrices d)
  map_add' X Y := by
    change (e).symm (X.matrices d + Y.matrices d) = _
    rw [map_add]
  map_smul' c X := by
    change (e).symm (c • X.matrices d) = _
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    change (e).symm (X.matrices d * Y.matrices d - Y.matrices d * X.matrices d) = _
    rw [map_sub, map_mul, map_mul]
    rfl

@[simp] theorem harrisWittProjection_wittLie (X : Mat) :
    harrisWittProjection d r (harrisWittLie d r X) = X := by
  change (e).symm ((harrisWittLie d r X).matrices d) = X
  simp

private theorem harrisWittLie_bracket (Y : Mat) (X : 𝔤) :
    ⁅harrisWittLie d r Y, X⁆ = harrisWittLie d r ⁅Y, harrisWittProjection d r X⁆ := by
  apply HarrisLieAlgebra.ext
  · change (0 : ℂ) * X.factor - X.factor * 0 = 0
    simp
  · funext i
    rw [HarrisLieAlgebra.matrices_lie, harrisWittLie_matrices, harrisWittLie_matrices,
      Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
    by_cases hi : i = d
    · subst i
      simp only [Pi.single_eq_same]
      change e Y * X.matrices d - X.matrices d * e Y =
        e ⁅Y, (e).symm (X.matrices d)⁆
      rw [Ring.lie_def, map_sub, map_mul, map_mul, AlgEquiv.apply_symm_apply]
    · simp [Pi.single_eq_of_ne hi]

/-- The distinguished split element of the Harris Iwasawa sum. -/
def harrisWittSplitElement : 𝔤 := harrisWittLie d r (splitElement a b)

/-- The Levi Lie algebra, defined by commutation with the split element. -/
def harrisWittLevi : LieSubalgebra ℂ 𝔤 where
  carrier := {X | ⁅harrisWittSplitElement d r, X⁆ = 0}
  zero_mem' := lie_zero _
  add_mem' {X Y} hX hY := by
    change ⁅harrisWittSplitElement d r, X⁆ = 0 at hX
    change ⁅harrisWittSplitElement d r, Y⁆ = 0 at hY
    change ⁅harrisWittSplitElement d r, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  smul_mem' c X hX := by
    change ⁅harrisWittSplitElement d r, X⁆ = 0 at hX
    change ⁅harrisWittSplitElement d r, c • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change ⁅harrisWittSplitElement d r, X⁆ = 0 at hX
    change ⁅harrisWittSplitElement d r, Y⁆ = 0 at hY
    change ⁅harrisWittSplitElement d r, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

theorem mem_harrisWittLevi (X : 𝔤) :
    X ∈ harrisWittLevi d r ↔
      ∀ i j, weight a b i ≠ weight a b j → harrisWittProjection d r X i j = 0 := by
  change ⁅harrisWittLie d r (splitElement a b), X⁆ = 0 ↔ _
  rw [harrisWittLie_bracket, ← map_zero (harrisWittLie d r),
    (harrisWittLie_injective d r).eq_iff, lie_splitElement_eq_zero_iff]

theorem harrisWittPositive_of_pos_eigen (n : ℕ) (X : 𝔤)
    (hX : ⁅harrisWittSplitElement d r, X⁆ = ((n + 1 : ℕ) : ℂ) • X) :
    X ∈ harrisWittPositive d r := by
  let Y := harrisWittProjection d r X
  let c : ℂ := ((n + 1 : ℕ) : ℂ)
  have hY : ⁅splitElement a b, Y⁆ = c • Y := by
    have h := congrArg (harrisWittProjection d r) hX
    rw [LieHom.map_lie, map_smul, harrisWittSplitElement,
      harrisWittProjection_wittLie] at h
    exact h
  have hp : Y ∈ positive a b := by
    intro i j hij
    have he := congrArg (fun M : Mat => M i j) hY
    rw [lie_splitElement_apply, Matrix.smul_apply, smul_eq_mul] at he
    by_contra hn
    have hcoeff : ((weight a b i - weight a b j : ℤ) : ℂ) = c := mul_right_cancel₀ hn he
    have hdiff : weight a b i - weight a b j = ((n + 1 : ℕ) : ℤ) := by
      change ((weight a b i - weight a b j : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) at hcoeff
      exact_mod_cast hcoeff
    omega
  have hEq : c • harrisWittLie d r Y = c • X := by
    rw [← map_smul, ← hY, ← harrisWittLie_bracket]
    exact hX
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact ⟨Y, hp, smul_right_injective _ hc hEq⟩

theorem span_integral_harrisWittSplit_eigenvectors :
    Submodule.span ℂ {X : 𝔤 | ∃ k : ℤ,
      ⁅harrisWittSplitElement d r, X⁆ = (k : ℂ) • X} = ⊤ := by
  let S := Submodule.span ℂ {X : 𝔤 | ∃ k : ℤ,
    ⁅harrisWittSplitElement d r, X⁆ = (k : ℂ) • X}
  let f := harrisWittLie d r
  let p := harrisWittProjection d r
  have hf : Submodule.span ℂ {Y : Mat | ∃ k : ℤ, ⁅splitElement a b, Y⁆ = (k : ℂ) • Y}
      ≤ S.comap f.toLinearMap := by
    rw [Submodule.span_le]
    rintro Y ⟨k, hk⟩
    apply Submodule.subset_span
    refine ⟨k, ?_⟩
    change ⁅f (splitElement a b), f Y⁆ = (k : ℂ) • f Y
    rw [← LieHom.map_lie, hk, map_smul]
  rw [span_integral_splitElement_eigenvectors] at hf
  apply top_unique
  intro X _
  have hX : f (p X) ∈ S := hf Submodule.mem_top
  have hres : X - f (p X) ∈ S := by
    apply Submodule.subset_span
    refine ⟨0, ?_⟩
    change ⁅harrisWittLie d r (splitElement a b), X - f (p X)⁆ = ((0 : ℤ) : ℂ) • (X - f (p X))
    rw [harrisWittLie_bracket, map_sub]
    change f ⁅splitElement a b, p X - p (f (p X))⁆ = ((0 : ℤ) : ℂ) • _
    rw [show p (f (p X)) = p X from harrisWittProjection_wittLie d r (p X),
      sub_self, lie_zero, map_zero, Int.cast_zero, zero_smul]
  exact sub_add_cancel X (f (p X)) ▸ S.add_mem hres hX

private theorem bracket_positive_of_weight_zero {X Y : Mat}
    (hX : ⁅splitElement a b, X⁆ = 0) (hY : Y ∈ positive a b) : ⁅X, Y⁆ ∈ positive a b := by
  have hX' := (lie_splitElement_eq_zero_iff a b X).mp hX
  intro i j hab
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hXY : ∑ k, X i k * Y k j = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : weight a b i = weight a b k
    · rw [mem_positive.mp hY k j (h ▸ hab), mul_zero]
    · rw [hX' i k h, zero_mul]
  have hYX : ∑ k, Y i k * X k j = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : weight a b k = weight a b j
    · rw [mem_positive.mp hY i k (h.symm ▸ hab), zero_mul]
    · rw [hX' k j h, mul_zero]
  rw [hXY, hYX, sub_zero]

theorem harrisWittLevi_normalizes_positive (X : harrisWittLevi d r)
    (Y : harrisWittPositive d r) :
    ⁅(X : 𝔤), (Y : 𝔤)⁆ ∈ harrisWittPositive d r := by
  obtain ⟨W, hW, hWY⟩ := Y.2
  have hX := congrArg (harrisWittProjection d r)
    (show ⁅harrisWittSplitElement d r, (X : 𝔤)⁆ = 0 from X.2)
  rw [LieHom.map_lie, harrisWittSplitElement, harrisWittProjection_wittLie, map_zero] at hX
  refine ⟨⁅harrisWittProjection d r X, W⁆, bracket_positive_of_weight_zero r hX hW, ?_⟩
  rw [← hWY]
  calc
    _ = -(harrisWittLie d r ⁅W, harrisWittProjection d r X⁆) := by
      rw [← map_neg, lie_skew]
      rfl
    _ = -⁅harrisWittLie d r W, (X : 𝔤)⁆ :=
      congrArg Neg.neg (harrisWittLie_bracket d r W X).symm
    _ = _ := lie_skew _ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The split centralizer acts on the Harris positive coinvariants. -/
def harrisWittCoinvariantLie (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V) :
    harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ (harrisWittCoinvariants d r π) :=
  normalizerCoinvariantLie π (harrisWittPositive d r) (harrisWittLevi d r).incl
    (harrisWittLevi_normalizes_positive d r)

theorem exists_harrisWittCenterProjection [Fintype I] :
    ∃ p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U (harrisWittLevi d r)),
      ∀ z : Subalgebra.center ℂ (U 𝔤),
        (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (harrisWittLevi d r).incl
          (p z : U (harrisWittLevi d r)) ∈ positiveRightIdeal (harrisWittSplitElement d r) := by
  let _ : FiniteDimensional ℂ 𝔤 :=
    (inferInstance : FiniteDimensional ℂ (ℂ × (I → Mat)))
  exact exists_centerProjection (harrisWittLevi d r).incl (harrisWittSplitElement d r)
    (span_integral_harrisWittSplit_eigenvectors d r) Subtype.val_injective (by
      intro X
      constructor
      · rintro ⟨Y, rfl⟩
        exact Y.2
      · intro h
        exact ⟨⟨X, h⟩, rfl⟩)

theorem harrisWittCoinvariantLie_lift_center
    (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U (harrisWittLevi d r)))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤),
      (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (harrisWittLevi d r).incl
        (p z : U (harrisWittLevi d r)) ∈ positiveRightIdeal (harrisWittSplitElement d r))
    (κ : Subalgebra.center ℂ (U 𝔤) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U 𝔤), UniversalEnvelopingAlgebra.lift ℂ π z = κ z • 1)
    (z : Subalgebra.center ℂ (U 𝔤)) :
    UniversalEnvelopingAlgebra.lift ℂ (harrisWittCoinvariantLie d r π) (p z) = κ z • 1 :=
  normalizerCoinvariantLie_lift_center π (harrisWittPositive d r) (harrisWittLevi d r).incl
    (harrisWittLevi_normalizes_positive d r) (harrisWittSplitElement d r)
    (harrisWittPositive_of_pos_eigen d r) p hp κ hκ z

end Langlands.Shimura
