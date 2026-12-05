import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The Hermitian form of Appell–Humbert data and periodic entire functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex

variable {d : ℕ} (E : LinearMap.BilinForm ℝ (Fin d → ℂ))

/-- `H(x, y)` is additive in `x`. -/
lemma appellHumbertHermitian_add_left (x x' y : Fin d → ℂ) :
    appellHumbertHermitian E (x + x') y =
      appellHumbertHermitian E x y + appellHumbertHermitian E x' y := by
  simp only [appellHumbertHermitian, smul_add, map_add, LinearMap.add_apply, ofReal_add]
  ring

/-- `H(x, y)` is real homogeneous in `x`. -/
lemma appellHumbertHermitian_real_smul_left (r : ℝ) (x y : Fin d → ℂ) :
    appellHumbertHermitian E (r • x) y = r * appellHumbertHermitian E x y := by
  simp only [appellHumbertHermitian, smul_comm I r x, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ofReal_mul]
  ring

/-- `H(i x, y) = i H(x, y)`. -/
lemma appellHumbertHermitian_I_smul_left (x y : Fin d → ℂ) :
    appellHumbertHermitian E (I • x) y = I * appellHumbertHermitian E x y := by
  have h : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]
  simp only [appellHumbertHermitian, h, map_neg, LinearMap.neg_apply, ofReal_neg]
  linear_combination (-(E x y : ℂ)) * I_sq

/-- `H(x, y)` is complex linear in `x`. -/
lemma appellHumbertHermitian_smul_left (a : ℂ) (x y : Fin d → ℂ) :
    appellHumbertHermitian E (a • x) y = a * appellHumbertHermitian E x y := by
  have ha : a • x = a.re • x + a.im • (I • x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      ← add_smul]
    congr 1
    exact (re_add_im a).symm
  rw [ha, appellHumbertHermitian_add_left, appellHumbertHermitian_real_smul_left,
    appellHumbertHermitian_real_smul_left, appellHumbertHermitian_I_smul_left]
  conv_rhs => rw [← re_add_im a]
  ring

/-- `H(x, y)` is real homogeneous in `y`. -/
lemma appellHumbertHermitian_real_smul_right (r : ℝ) (x y : Fin d → ℂ) :
    appellHumbertHermitian E x (r • y) = r * appellHumbertHermitian E x y := by
  simp only [appellHumbertHermitian, map_smul, smul_eq_mul, ofReal_mul]
  ring

/-- `H(n x, y) = n H(x, y)` for a natural number `n`. -/
lemma appellHumbertHermitian_nsmul_left (n : ℕ) (x y : Fin d → ℂ) :
    appellHumbertHermitian E (n • x) y = n * appellHumbertHermitian E x y := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, appellHumbertHermitian_real_smul_left, ofReal_natCast]

/-- `H(x, n y) = n H(x, y)` for a natural number `n`. -/
lemma appellHumbertHermitian_nsmul_right (n : ℕ) (x y : Fin d → ℂ) :
    appellHumbertHermitian E x (n • y) = n * appellHumbertHermitian E x y := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, appellHumbertHermitian_real_smul_right, ofReal_natCast]

/-- `H(x, y)` vanishes for `x = 0`. -/
lemma appellHumbertHermitian_zero_left (y : Fin d → ℂ) : appellHumbertHermitian E 0 y = 0 := by
  simp [appellHumbertHermitian]

/-- The complex linear form `x ↦ H(x, y)`. -/
def appellHumbertHermitianLeft (y : Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun x := appellHumbertHermitian E x y
  map_add' x x' := appellHumbertHermitian_add_left E x x' y
  map_smul' a x := appellHumbertHermitian_smul_left E a x y

/-- `x ↦ H(x, y)` is entire. -/
lemma differentiable_appellHumbertHermitian_left (y : Fin d → ℂ) :
    Differentiable ℂ (fun x => appellHumbertHermitian E x y) :=
  (LinearMap.toContinuousLinearMap (appellHumbertHermitianLeft E y)).differentiable

/-- For an alternating form invariant under `i`, the form `H` is Hermitian up to its
imaginary part: `H(x, y) - H(y, x) = 2 i E(x, y)`. -/
lemma appellHumbertHermitian_sub_swap (hE : E.IsAlt)
    (hI : ∀ x y : Fin d → ℂ, E (I • x) (I • y) = E x y) (x y : Fin d → ℂ) :
    appellHumbertHermitian E x y - appellHumbertHermitian E y x = 2 * I * E x y := by
  have h1 : E (I • x) y = E (I • y) x := by
    calc E (I • x) y = E (I • I • x) (I • y) := (hI _ _).symm
      _ = E (-x) (I • y) := by rw [smul_smul, I_mul_I, neg_one_smul]
      _ = -E x (I • y) := by rw [map_neg, LinearMap.neg_apply]
      _ = E (I • y) x := LinearMap.BilinForm.IsAlt.neg_eq hE x (I • y)
  have h2 : E y x = -E x y := (LinearMap.BilinForm.IsAlt.neg_eq hE x y).symm
  simp only [appellHumbertHermitian, h1, h2, ofReal_neg]
  ring

/-- Translating the argument of the canonical-factor expression multiplies it by
`exp(π H(y, l))`. -/
lemma appellHumbertFactor_add {Λ : Submodule ℤ (Fin d → ℂ)} (α : Λ → ℂ) (l : Λ)
    (z y : Fin d → ℂ) :
    appellHumbertFactor E α l (z + y) =
      appellHumbertFactor E α l z * exp ((Real.pi : ℂ) * appellHumbertHermitian E y l) := by
  simp only [appellHumbertFactor, appellHumbertHermitian_add_left, mul_add]
  rw [add_right_comm, exp_add]
  ring

/-- An entire function on `ℂ^d` invariant under a full lattice is constant. -/
theorem eq_of_differentiable_of_periodic (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {G : (Fin d → ℂ) → ℂ} (hG : Differentiable ℂ G)
    (hper : ∀ (z : Fin d → ℂ) (l : Λ), G (z + l) = G z) (z w : Fin d → ℂ) : G z = G w := by
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let b := b₀.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range b) = Λ :=
    Module.Basis.ofZLatticeBasis_span (K := ℝ) (L := Λ) b₀
  have hfract : ∀ x, G (ZSpan.fract b x) = G x := by
    intro x
    have hmem : ((ZSpan.floor b x : Submodule.span ℤ (Set.range b)) : Fin d → ℂ) ∈ Λ :=
      hspan.le (ZSpan.floor b x).2
    have h := hper (ZSpan.fract b x) ⟨_, hmem⟩
    rw [ZSpan.fract_apply, sub_add_cancel] at h
    exact h.symm
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  have hb : Bornology.IsBounded (Set.range G) := by
    refine (hK.image hG.continuous).isBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨ZSpan.fract b x, subset_closure (ZSpan.fract_mem_fundamentalDomain b x), hfract x⟩
  exact hG.apply_eq_apply_of_bounded hb z w

end Langlands.AbelianScheme
