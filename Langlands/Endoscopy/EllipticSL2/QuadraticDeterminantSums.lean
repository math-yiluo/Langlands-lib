import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantCoordinates

/-! # Stable and signed sums in determinant coordinates -/

noncomputable section
open scoped QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
open Langlands.Stabilization.Elliptic.SL2 (IdeleLabels)
local notation "sgn" => Langlands.Stabilization.Elliptic.SL2.sign

variable {K : Type} [Field K] [NumberField K] {d : K} [Fact (¬ IsSquare d)]
  {A Y : Type*} [Fintype A]

/-- Use `true` for the endoscopic character and `false` for the trivial character. -/
def weight (twist : Bool) (q : IdeleLabels d) : ℂ := if twist then sgn d q else 1

def localWeight (twist b : Bool) : ℂ := if twist && b then -1 else 1

def pair (twist : Bool) (w : Bool → ℂ) : ℂ :=
  if twist then w false - w true else w false + w true

theorem pair_eq_sum (twist : Bool) (w : Bool → ℂ) :
    pair twist w = ∑ b : Bool, localWeight twist b * w b := by
  cases twist <;> simp [pair, localWeight] <;> ring

open scoped Classical in
theorem prod_pair (twist : Bool) (w : A → Bool → ℂ) :
    (∏ i, pair twist (w i)) = ∑ b : A → Bool,
      (∏ i, localWeight twist (b i)) * ∏ i, w i (b i) := by
  simp only [pair_eq_sum, Fintype.prod_sum, Finset.prod_mul_distrib]

namespace Selection
variable (P : Selection d A) (twist : Bool) (e : Y ≃ IdeleLabels d)

theorem weight_assemble (x : P.away) (b : A → Bool) :
    weight twist (P.assemble (x,b)) = weight twist x.val * ∏ i, localWeight twist (b i) := by
  cases twist
  · simp [weight, localWeight]
  · simpa only [weight, localWeight, Bool.true_and, ite_true] using P.sign_assemble x b

open scoped Classical in
/-- Sum over the local alternatives while keeping the class outside the selected places fixed. -/
def slice (W : Y → ℂ) (x : P.away) : ℂ :=
  ∑ b : A → Bool, (∏ i, localWeight twist (b i)) * W (e.symm (P.assemble (x,b)))

theorem tsum_slice (W : Y → ℂ) (hf : (Function.support W).Finite) :
    (∑' y, weight twist (e y) * W y) = ∑' x : P.away, weight twist x.val * P.slice twist e W x := by
  classical
  let E := P.assemble.trans e.symm
  let f := fun y => weight twist (e y) * W y
  have hs : Summable f := summable_of_hasFiniteSupport (hf.subset (by
    intro y hy h
    exact hy (mul_eq_zero_of_right _ h)))
  have hE : Summable (f ∘ E) := E.summable_iff.mpr hs
  change (∑' y, f y) = _
  rw [← E.tsum_eq f]
  change (∑' p, (f ∘ E) p) = _
  rw [hE.tsum_prod]
  apply tsum_congr
  intro x
  rw [tsum_fintype, slice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, E, f, Equiv.trans_apply, Equiv.apply_symm_apply,
    P.weight_assemble, mul_assoc]

theorem slice_expansion {J : Type*} [Fintype J] (W : Y → ℂ) (x : P.away)
    (c : J → ℂ) (w : J → A → Bool → ℂ)
    (hw : ∀ b, W (e.symm (P.assemble (x,b))) = ∑ j, c j * ∏ i, w j i (b i)) :
    P.slice twist e W x = ∑ j, c j * ∏ i, pair twist (w j i) := by
  classical
  simp only [slice, hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- Neither the number nor the factors of the finite expansions have to be uniform
across the complementary classes. Only the original orbital values need finite support. -/
theorem tsum_expansion {J : P.away → Type*} [∀ x, Fintype (J x)]
    (W : Y → ℂ) (hf : (Function.support W).Finite)
    (c : ∀ x, J x → ℂ) (w : ∀ x, J x → A → Bool → ℂ)
    (hw : ∀ x b, W (e.symm (P.assemble (x,b))) = ∑ j, c x j * ∏ i, w x j i (b i)) :
    (∑' y, weight twist (e y) * W y) =
      ∑' x : P.away, weight twist x.val * ∑ j, c x j * ∏ i, pair twist (w x j i) := by
  rw [P.tsum_slice twist e W hf]
  exact tsum_congr fun x => congrArg _ (P.slice_expansion twist e W x (c x) (w x) (hw x))

theorem tsum_tensor (W : Y → ℂ) (hf : (Function.support W).Finite)
    (c : P.away → ℂ) (w : A → Bool → ℂ)
    (hw : ∀ x b, W (e.symm (P.assemble (x,b))) = c x * ∏ i, w i (b i)) :
    (∑' y, weight twist (e y) * W y) =
      (∑' x : P.away, weight twist x.val * c x) * ∏ i, pair twist (w i) := by
  rw [P.tsum_expansion (J := fun _ => Unit) twist e W hf (fun x _ => c x) (fun _ _ => w)
    (fun x b => by simpa using hw x b)]
  simp only [Fintype.sum_unique, ← mul_assoc, tsum_mul_right]

end Selection
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
