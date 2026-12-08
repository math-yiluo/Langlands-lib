import Langlands.Covering.KazhdanPatterson.AdelicCocycle

/-!
# Restricting families of local cover elements to a set of places

For local central extensions `Ẽ_i` glued along lifted levels, `restrictIn S x` keeps the
components of a restricted family `x` at the indices in `S` and replaces the others by `1`. The
families `restrictIn S x` and `restrictIn Sᶜ y` commute, and `x` is the product of its two
restrictions. For local functions `F i` equal to `1` on the lifted level outside a finite set `S`,
the finite product `∏ᶠ i, F i (x i)` splits into the part over `S` and the part outside `S`;
this gives the exchange identity `exchange_finprod_restrictIn` used for pure tensors.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open Function

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} {A : Type*}
  [CommGroup A] (D : RestrictedProductCocycleData K A)

open scoped Classical in
/-- The family equal to `x` at the indices in `S` and to `1` at the other indices. -/
def restrictIn (S : Set ι) : D.RestrictedLocalCovers →* D.RestrictedLocalCovers where
  toFun x := ⟨fun i => if i ∈ S then x i else 1, x.eventually.mono fun i h => by
    dsimp only
    split_ifs
    · exact h
    · exact one_mem _⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro i
    change (if i ∈ S then (1 : D.RestrictedLocalCovers) i else 1) = 1
    split_ifs <;> rfl
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro i
    change (if i ∈ S then x i * y i else 1) = (if i ∈ S then x i else 1) * (if i ∈ S then y i else 1)
    split_ifs
    · rfl
    · exact (one_mul 1).symm

variable {D}

theorem restrictIn_apply_of_mem {S : Set ι} (x : D.RestrictedLocalCovers) {i : ι} (hi : i ∈ S) :
    D.restrictIn S x i = x i := by
  classical
  change (if i ∈ S then x i else 1) = x i
  simp [hi]

theorem restrictIn_apply_of_notMem {S : Set ι} (x : D.RestrictedLocalCovers) {i : ι}
    (hi : i ∉ S) : D.restrictIn S x i = 1 := by
  classical
  change (if i ∈ S then x i else 1) = 1
  simp [hi]

variable (D)

/-- A family is the product of its restrictions to `S` and to the complement of `S`. -/
theorem restrictIn_mul_restrictIn_compl (S : Set ι) (x : D.RestrictedLocalCovers) :
    D.restrictIn S x * D.restrictIn Sᶜ x = x := by
  apply RestrictedProduct.ext
  intro i
  change D.restrictIn S x i * D.restrictIn Sᶜ x i = x i
  by_cases hi : i ∈ S
  · rw [restrictIn_apply_of_mem x hi, restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hi),
      mul_one]
  · rw [restrictIn_apply_of_notMem x hi, restrictIn_apply_of_mem x (Set.mem_compl hi), one_mul]

/-- Families supported on `S` commute with families supported on the complement of `S`. -/
theorem commute_restrictIn_restrictIn_compl (S : Set ι) (x y : D.RestrictedLocalCovers) :
    Commute (D.restrictIn S x) (D.restrictIn Sᶜ y) := by
  apply RestrictedProduct.ext
  intro i
  change D.restrictIn S x i * D.restrictIn Sᶜ y i = D.restrictIn Sᶜ y i * D.restrictIn S x i
  by_cases hi : i ∈ S
  · rw [restrictIn_apply_of_notMem y (Set.notMem_compl_iff.mpr hi), mul_one, one_mul]
  · rw [restrictIn_apply_of_notMem x hi, mul_one, one_mul]

theorem restrictIn_restrictIn_compl (S : Set ι) (x : D.RestrictedLocalCovers) :
    D.restrictIn S (D.restrictIn Sᶜ x) = 1 := by
  apply RestrictedProduct.ext
  intro i
  change D.restrictIn S (D.restrictIn Sᶜ x) i = 1
  by_cases hi : i ∈ S
  · rw [restrictIn_apply_of_mem _ hi, restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hi)]
  · rw [restrictIn_apply_of_notMem _ hi]

theorem restrictIn_restrictIn (S : Set ι) (x : D.RestrictedLocalCovers) :
    D.restrictIn S (D.restrictIn S x) = D.restrictIn S x := by
  apply RestrictedProduct.ext
  intro i
  change D.restrictIn S (D.restrictIn S x) i = D.restrictIn S x i
  by_cases hi : i ∈ S
  · rw [restrictIn_apply_of_mem _ hi]
  · rw [restrictIn_apply_of_notMem _ hi, restrictIn_apply_of_notMem _ hi]

/-- The images in the cover of families supported on `S` and on its complement commute. -/
theorem commute_coverMap_restrictIn_restrictIn_compl (S : Set ι) (x y : D.RestrictedLocalCovers) :
    Commute (D.coverMap (D.restrictIn S x)) (D.coverMap (D.restrictIn Sᶜ y)) :=
  (D.commute_restrictIn_restrictIn_compl S x y).map D.coverMap

theorem coverMap_restrictIn_mul_restrictIn_compl (S : Set ι) (x : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn S x) * D.coverMap (D.restrictIn Sᶜ x) = D.coverMap x := by
  rw [← map_mul, D.restrictIn_mul_restrictIn_compl]

section Finprod

variable {M : Type*} [CommMonoid M]

/-- A product over all indices with finite support splits into the parts over `S` and over its
complement. -/
theorem finprod_eq_finprod_mem_mul_finprod_mem_compl {α : Type*} (f : α → M) (S : Set α)
    (hf : (mulSupport f).Finite) :
    ∏ᶠ i, f i = (∏ᶠ i ∈ S, f i) * ∏ᶠ i ∈ Sᶜ, f i := by
  rw [← finprod_mem_univ, ← Set.union_compl_self S,
    finprod_mem_union' disjoint_compl_right (hf.subset Set.inter_subset_right)
      (hf.subset Set.inter_subset_right)]

variable {D}

/-- For local functions equal to `1` on the lifted level outside a finite set `S`, the values on a
restricted family have finite support. -/
theorem finite_mulSupport_of_eq_one_off (F : ∀ i, (D.localCocycle i).Extension → M) {S : Set ι}
    (hS : S.Finite) (hF : ∀ i ∉ S, ∀ k ∈ D.liftedLevel i, F i k = 1)
    (x : D.RestrictedLocalCovers) : (mulSupport fun i => F i (x i)).Finite := by
  refine (hS.union (Filter.eventually_cofinite.mp x.eventually)).subset fun i hi => ?_
  by_contra h
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h
  exact hi (hF i h.1 _ h.2)

/-- **Splitting a pure tensor along `S`.** For local functions `F i` equal to `1` on the lifted
level outside a finite set `S`, the product of the values on the family equal to `a` on `S` and
to `b` outside `S` is the product of the values of `a` over `S` and of `b` outside `S`. -/
theorem finprod_restrictIn_mul_restrictIn_compl (F : ∀ i, (D.localCocycle i).Extension → M)
    {S : Set ι} (hS : S.Finite) (hF : ∀ i ∉ S, ∀ k ∈ D.liftedLevel i, F i k = 1)
    (a b : D.RestrictedLocalCovers) :
    ∏ᶠ i, F i ((D.restrictIn S a * D.restrictIn Sᶜ b) i) =
      (∏ᶠ i ∈ S, F i (a i)) * ∏ᶠ i ∈ Sᶜ, F i (b i) := by
  rw [finprod_eq_finprod_mem_mul_finprod_mem_compl _ S
    (finite_mulSupport_of_eq_one_off F hS hF _)]
  congr 1
  · refine finprod_mem_congr rfl fun i hi => ?_
    change F i (D.restrictIn S a i * D.restrictIn Sᶜ b i) = F i (a i)
    rw [restrictIn_apply_of_mem a hi, restrictIn_apply_of_notMem b (Set.notMem_compl_iff.mpr hi),
      mul_one]
  · refine finprod_mem_congr rfl fun i hi => ?_
    change F i (D.restrictIn S a i * D.restrictIn Sᶜ b i) = F i (b i)
    rw [restrictIn_apply_of_notMem a hi, restrictIn_apply_of_mem b hi, one_mul]

/-- The values of the restriction to `S` of a family: the factors outside `S` are `F i 1 = 1`. -/
theorem finprod_restrictIn (F : ∀ i, (D.localCocycle i).Extension → M) {S : Set ι}
    (hS : S.Finite) (hF : ∀ i ∉ S, ∀ k ∈ D.liftedLevel i, F i k = 1) (a : D.RestrictedLocalCovers) :
    ∏ᶠ i, F i (D.restrictIn S a i) = ∏ᶠ i ∈ S, F i (a i) := by
  have h := finprod_restrictIn_mul_restrictIn_compl F hS hF a 1
  rw [map_one, mul_one] at h
  rw [h, finprod_mem_eq_one_of_forall_eq_one (s := Sᶜ) (f := fun i => F i ((1 : D.RestrictedLocalCovers) i))
    fun i hi => hF i hi _ (one_mem _), mul_one]

/-- **Exchange identity for pure tensors.** For local functions `F i` equal to `1` on the lifted
level outside a finite set `S`, write `P(z) = ∏ᶠ i, F i (z i)`. Then exchanging the components
outside `S` between two families supported on `S` does not change the product of the values:
`P(a_S b^S) P(a'_S) = P(a_S) P(a'_S b^S)`. -/
theorem exchange_finprod_restrictIn (F : ∀ i, (D.localCocycle i).Extension → M) {S : Set ι}
    (hS : S.Finite) (hF : ∀ i ∉ S, ∀ k ∈ D.liftedLevel i, F i k = 1)
    (a a' b : D.RestrictedLocalCovers) :
    (∏ᶠ i, F i ((D.restrictIn S a * D.restrictIn Sᶜ b) i)) * ∏ᶠ i, F i (D.restrictIn S a' i) =
      (∏ᶠ i, F i (D.restrictIn S a i)) *
        ∏ᶠ i, F i ((D.restrictIn S a' * D.restrictIn Sᶜ b) i) := by
  rw [finprod_restrictIn_mul_restrictIn_compl F hS hF, finprod_restrictIn_mul_restrictIn_compl F hS hF,
    finprod_restrictIn F hS hF, finprod_restrictIn F hS hF]
  ac_rfl

end Finprod

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
