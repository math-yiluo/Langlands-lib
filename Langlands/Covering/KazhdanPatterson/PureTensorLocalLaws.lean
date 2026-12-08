import Langlands.Covering.KazhdanPatterson.PlaceSetRestriction

/-!
# Local laws of the factors of a nonzero pure tensor

Let `f` be a function on the cover glued from local central extensions which is a pure tensor:
`f (coverMap x) = ∏ᶠ i, F i (x i)` for local functions `F i` equal to `1` on the lifted level
outside a finite set. If `f` is not identically zero, a left or right transformation law of `f`
under the local factor at one index is inherited by the local function `F i` at that index:
`F i (y * g) = c * F i g` when `f (localEmbedding i y * e) = c * f e` for all `e`, and similarly
on the right. The comparison uses the family `replaceAt x i g`, which agrees with `x` except at
`i`, where it is `g`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open Function

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} {A : Type*}
  [CommGroup A] (D : RestrictedProductCocycleData K A) [DecidableEq ι]

/-- The restricted family equal to `x` at every index except `i`, where it is `g`. -/
def replaceAt (x : D.RestrictedLocalCovers) (i : ι) (g : (D.localCocycle i).Extension) :
    D.RestrictedLocalCovers :=
  x * RestrictedProduct.mulSingle D.liftedLevel i ((x i)⁻¹ * g)

variable {D}

@[simp]
theorem replaceAt_apply_self (x : D.RestrictedLocalCovers) (i : ι)
    (g : (D.localCocycle i).Extension) : D.replaceAt x i g i = g := by
  change x i * RestrictedProduct.mulSingle D.liftedLevel i ((x i)⁻¹ * g) i = g
  rw [RestrictedProduct.mulSingle_eq_same, mul_inv_cancel_left]

theorem replaceAt_apply_of_ne (x : D.RestrictedLocalCovers) {i j : ι} (h : j ≠ i)
    (g : (D.localCocycle i).Extension) : D.replaceAt x i g j = x j := by
  change x j * RestrictedProduct.mulSingle D.liftedLevel i ((x i)⁻¹ * g) j = x j
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, mul_one]

theorem mulSingle_mul_replaceAt (x : D.RestrictedLocalCovers) (i : ι)
    (y g : (D.localCocycle i).Extension) :
    RestrictedProduct.mulSingle D.liftedLevel i y * D.replaceAt x i g = D.replaceAt x i (y * g) := by
  apply RestrictedProduct.ext
  intro j
  change RestrictedProduct.mulSingle D.liftedLevel i y j * D.replaceAt x i g j =
    D.replaceAt x i (y * g) j
  by_cases h : j = i
  · subst j
    rw [RestrictedProduct.mulSingle_eq_same, replaceAt_apply_self, replaceAt_apply_self]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, replaceAt_apply_of_ne x h,
      replaceAt_apply_of_ne x h, one_mul]

theorem replaceAt_mul_mulSingle (x : D.RestrictedLocalCovers) (i : ι)
    (g k : (D.localCocycle i).Extension) :
    D.replaceAt x i g * RestrictedProduct.mulSingle D.liftedLevel i k = D.replaceAt x i (g * k) := by
  apply RestrictedProduct.ext
  intro j
  change D.replaceAt x i g j * RestrictedProduct.mulSingle D.liftedLevel i k j =
    D.replaceAt x i (g * k) j
  by_cases h : j = i
  · subst j
    rw [RestrictedProduct.mulSingle_eq_same, replaceAt_apply_self, replaceAt_apply_self]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, replaceAt_apply_of_ne x h,
      replaceAt_apply_of_ne x h, mul_one]

variable (D) in
/-- Left multiplication by a local element changes only the component at its index. -/
theorem localEmbedding_mul_coverMap_replaceAt (x : D.RestrictedLocalCovers) (i : ι)
    (y g : (D.localCocycle i).Extension) :
    D.localEmbedding i y * D.coverMap (D.replaceAt x i g) = D.coverMap (D.replaceAt x i (y * g)) := by
  rw [localEmbedding, MonoidHom.comp_apply, ← map_mul]
  exact congrArg D.coverMap (mulSingle_mul_replaceAt x i y g)

variable (D) in
/-- Right multiplication by a local element changes only the component at its index. -/
theorem coverMap_replaceAt_mul_localEmbedding (x : D.RestrictedLocalCovers) (i : ι)
    (g k : (D.localCocycle i).Extension) :
    D.coverMap (D.replaceAt x i g) * D.localEmbedding i k = D.coverMap (D.replaceAt x i (g * k)) := by
  rw [localEmbedding, MonoidHom.comp_apply, ← map_mul]
  exact congrArg D.coverMap (replaceAt_mul_mulSingle x i g k)

section Values

variable {M : Type*} [CommMonoidWithZero M] [IsRightCancelMulZero M]
  (F : ∀ i, (D.localCocycle i).Extension → M)
  {S : Set ι} (hS : S.Finite) (hF : ∀ i ∉ S, ∀ k ∈ D.liftedLevel i, F i k = 1)
include hS hF

omit [IsRightCancelMulZero M] in
/-- The product of the values on `replaceAt x i g` is `F i g` times the product of the values of
`x` at the other indices. -/
theorem finprod_replaceAt (x : D.RestrictedLocalCovers) (i : ι) (g : (D.localCocycle i).Extension) :
    ∏ᶠ j, F j (D.replaceAt x i g j) = F i g * ∏ᶠ (j) (_ : j ≠ i), F j (x j) := by
  rw [← mul_finprod_cond_ne i (finite_mulSupport_of_eq_one_off F hS hF (D.replaceAt x i g)),
    replaceAt_apply_self]
  congr 1
  exact finprod_congr fun j => finprod_congr fun h => by rw [replaceAt_apply_of_ne x h]

/-- **Local law of a factor.** If the product of the values on a family `x₀` is nonzero, then a
relation `P(replaceAt x₀ i a) = c * P(replaceAt x₀ i b)` between products of values gives the
relation `F i a = c * F i b` between the local values. -/
theorem eq_mul_of_finprod_replaceAt (x₀ : D.RestrictedLocalCovers)
    (hx₀ : ∏ᶠ j, F j (x₀ j) ≠ 0) (i : ι) (a b : (D.localCocycle i).Extension) (c : M)
    (h : ∏ᶠ j, F j (D.replaceAt x₀ i a j) = c * ∏ᶠ j, F j (D.replaceAt x₀ i b j)) :
    F i a = c * F i b := by
  have hR : ∏ᶠ (j) (_ : j ≠ i), F j (x₀ j) ≠ 0 := by
    intro h0
    apply hx₀
    rw [← mul_finprod_cond_ne i (finite_mulSupport_of_eq_one_off F hS hF x₀), h0, mul_zero]
  rw [finprod_replaceAt F hS hF, finprod_replaceAt F hS hF, ← mul_assoc] at h
  exact mul_right_cancel₀ hR h

/-- **Left laws pass to the factors.** For a nonzero pure tensor `f`, if left multiplication by the
local element `y` at `i` multiplies `f` by `c`, then left multiplication by `y` multiplies the
factor `F i` by `c`. -/
theorem local_left_law (f : D.cocycle.Extension → M)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ j, F j (x j))
    (hne : ∃ x₀ : D.RestrictedLocalCovers, f (D.coverMap x₀) ≠ 0) (i : ι)
    (y : (D.localCocycle i).Extension) (c : M) (hy : ∀ e, f (D.localEmbedding i y * e) = c * f e)
    (g : (D.localCocycle i).Extension) : F i (y * g) = c * F i g := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [hf] at hx₀
  apply eq_mul_of_finprod_replaceAt F hS hF x₀ hx₀
  rw [← hf, ← hf, ← localEmbedding_mul_coverMap_replaceAt, hy]

/-- **Right laws pass to the factors.** For a nonzero pure tensor `f`, if right multiplication by
the local element `k` at `i` multiplies `f` by `c`, then right multiplication by `k` multiplies
the factor `F i` by `c`. -/
theorem local_right_law (f : D.cocycle.Extension → M)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ j, F j (x j))
    (hne : ∃ x₀ : D.RestrictedLocalCovers, f (D.coverMap x₀) ≠ 0) (i : ι)
    (k : (D.localCocycle i).Extension) (c : M) (hk : ∀ e, f (e * D.localEmbedding i k) = c * f e)
    (g : (D.localCocycle i).Extension) : F i (g * k) = c * F i g := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [hf] at hx₀
  apply eq_mul_of_finprod_replaceAt F hS hF x₀ hx₀
  rw [← hf, ← hf, ← coverMap_replaceAt_mul_localEmbedding, hk]

end Values

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
