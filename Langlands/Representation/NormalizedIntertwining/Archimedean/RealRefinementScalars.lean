import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRefinementQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteRefinedSwapScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars

/-!
# Normalizing scalars of real Levi blocks refined to their parameter characters

The normalizing ratio of a block permutation for blocks with real Langlands parameter lists, and
the normalizing ratio of the singleton refinement for the ordered characters of those lists, are
products over the inversions of a function of ordered pairs. For both, the product of the two
values on a pair and on the reversed pair agrees at nonreal effective differences. A product over
inversions satisfies the cocycle relation up to these reversed-pair products. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

set_option backward.isDefEq.respectTransparency false

/-! ## Products over inversions of a composite permutation -/

section Inversions

variable {m : ℕ} {M : Type*} [CommMonoid M]

/-- Under `(k, l) ↦ (σ⁻¹ k, σ⁻¹ l)`, the inversions of `σ'` on the indices permuted by `σ`
correspond to the ordered pairs `(i, j)` with `σ i < σ j` and `(σ' * σ) j < (σ' * σ) i`, with
either `i < j` or `i > j`. -/
theorem prod_permutationInversions_permuted (σ σ' : Equiv.Perm (Fin m))
    (g : Fin m × Fin m → M) :
    ∏ kl ∈ permutationInversions m σ', g (σ⁻¹ kl.1, σ⁻¹ kl.2) =
      ∏ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m =>
        σ ij.1 < σ ij.2 ∧ (σ' * σ) ij.2 < (σ' * σ) ij.1), g ij := by
  refine Finset.prod_nbij' (fun kl => (σ⁻¹ kl.1, σ⁻¹ kl.2)) (fun ij => (σ ij.1, σ ij.2))
    ?_ ?_ ?_ ?_ ?_
  · intro kl hkl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_permutationInversions_iff, Equiv.Perm.mul_apply] at hkl ⊢
    simpa using hkl
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_permutationInversions_iff, Equiv.Perm.mul_apply] at hij ⊢
    exact hij
  · intro kl _
    simp
  · intro ij _
    simp
  · intro kl _
    rfl

/-- **Cocycle defect of a product over inversions.** The product over the inversions of `σ'` on
the permuted indices times the product over the inversions of `σ` is the product over the
inversions of `σ' * σ` times the products of `g` on a pair and on the reversed pair, over the
inversions of `σ` that `σ' * σ` does not reverse. -/
theorem prod_permutationInversions_mul (σ σ' : Equiv.Perm (Fin m)) (g : Fin m × Fin m → M) :
    (∏ kl ∈ permutationInversions m σ', g (σ⁻¹ kl.1, σ⁻¹ kl.2)) *
        ∏ ij ∈ permutationInversions m σ, g ij =
      (∏ ij ∈ permutationInversions m (σ' * σ), g ij) *
        ∏ ij ∈ (permutationInversions m σ).filter
            (fun ij => ij ∉ permutationInversions m (σ' * σ)),
          g ij * g (ij.2, ij.1) := by
  classical
  set A := permutationInversions m σ with hA
  set C := permutationInversions m (σ' * σ) with hC
  let Bs := Finset.univ.filter (fun ij : Fin m × Fin m =>
    σ ij.1 < σ ij.2 ∧ (σ' * σ) ij.2 < (σ' * σ) ij.1)
  rw [prod_permutationInversions_permuted σ σ' g]
  have hB₁ : Bs.filter (fun ij => ij.1 < ij.2) = C.filter (fun ij => ij ∉ A) := by
    ext ij
    simp only [Bs, hA, hC, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_permutationInversions_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₃, h₂⟩, fun h => (lt_asymm h₁ h.2).elim⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨⟨?_, h₂⟩, h₁⟩
      rcases lt_trichotomy (σ ij.1) (σ ij.2) with h | h | h
      · exact h
      · exact absurd (σ.injective h) (ne_of_lt h₁)
      · exact absurd ⟨h₁, h⟩ h₃
  have hB₂ : ∏ ij ∈ Bs.filter (fun ij => ¬ ij.1 < ij.2), g ij =
      ∏ ij ∈ A.filter (fun ij => ij ∉ C), g (ij.2, ij.1) := by
    refine Finset.prod_nbij' (fun ij => (ij.2, ij.1)) (fun ij => (ij.2, ij.1)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [Bs, hA, hC, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_permutationInversions_iff] at hij ⊢
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hij
      have hne : ij.1 ≠ ij.2 := fun h => by rw [h] at h₁; exact lt_irrefl _ h₁
      refine ⟨⟨lt_of_le_of_ne (not_lt.mp h₃) (Ne.symm hne), h₁⟩, fun h => ?_⟩
      exact lt_asymm h₂ h.2
    · intro ij hij
      simp only [Bs, hA, hC, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_permutationInversions_iff] at hij ⊢
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hij
      refine ⟨⟨h₂, ?_⟩, not_lt.mpr h₁.le⟩
      rcases lt_trichotomy ((σ' * σ) ij.2) ((σ' * σ) ij.1) with h | h | h
      · exact absurd ⟨h₁, h⟩ h₃
      · exact absurd ((σ' * σ).injective h) (ne_of_gt h₁)
      · exact h
    · intro ij _
      rfl
    · intro ij _
      rfl
    · intro ij _
      rfl
  have hA' : ∏ ij ∈ A, g ij =
      (∏ ij ∈ A.filter (fun ij => ij ∈ C), g ij) * ∏ ij ∈ A.filter (fun ij => ij ∉ C), g ij :=
    (Finset.prod_filter_mul_prod_filter_not A _ _).symm
  have hC' : ∏ ij ∈ C, g ij =
      (∏ ij ∈ C.filter (fun ij => ij ∉ A), g ij) * ∏ ij ∈ C.filter (fun ij => ij ∈ A), g ij := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not C _ _).symm
  have hAC : C.filter (fun ij => ij ∈ A) = A.filter (fun ij => ij ∈ C) := by
    ext ij
    simp only [Finset.mem_filter]
    exact And.comm
  rw [← Finset.prod_filter_mul_prod_filter_not Bs (fun ij => ij.1 < ij.2), hB₁, hB₂, hA', hC',
    hAC, Finset.prod_mul_distrib]
  ac_rfl

/-- **Cross-multiplied cocycle of two products over inversions.** If `g` and `h` have equal
products on a pair and on the reversed pair, over the inversions of `σ` that `σ' * σ` does not
reverse, then the products over inversions built from `g` and from `h` satisfy the same cocycle
relation, in cross-multiplied form. -/
theorem prod_permutationInversions_cross (σ σ' : Equiv.Perm (Fin m)) (g h : Fin m × Fin m → M)
    (hgh : ∀ ij ∈ permutationInversions m σ, ij ∉ permutationInversions m (σ' * σ) →
      g ij * g (ij.2, ij.1) = h ij * h (ij.2, ij.1)) :
    (∏ kl ∈ permutationInversions m σ', g (σ⁻¹ kl.1, σ⁻¹ kl.2)) *
        (∏ ij ∈ permutationInversions m σ, g ij) *
        ∏ ij ∈ permutationInversions m (σ' * σ), h ij =
      (∏ kl ∈ permutationInversions m σ', h (σ⁻¹ kl.1, σ⁻¹ kl.2)) *
        (∏ ij ∈ permutationInversions m σ, h ij) *
        ∏ ij ∈ permutationInversions m (σ' * σ), g ij := by
  have hD : ∏ ij ∈ (permutationInversions m σ).filter
        (fun ij => ij ∉ permutationInversions m (σ' * σ)), g ij * g (ij.2, ij.1) =
      ∏ ij ∈ (permutationInversions m σ).filter
        (fun ij => ij ∉ permutationInversions m (σ' * σ)), h ij * h (ij.2, ij.1) :=
    Finset.prod_congr rfl fun ij hij =>
      hgh ij (Finset.mem_filter.mp hij).1 (Finset.mem_filter.mp hij).2
  rw [prod_permutationInversions_mul σ σ' g, prod_permutationInversions_mul σ σ' h, hD]
  ac_rfl

end Inversions

/-! ## Products over all pairs of entries of two lists -/

section ListPairs

variable {α β γ δ M : Type*} [CommMonoid M]

/-- The product of `f x y` over all pairs of an entry `x` of `xs` and an entry `y` of `ys`. -/
def listPairProduct (f : α → β → M) (xs : List α) (ys : List β) : M :=
  (xs.map fun x => (ys.map fun y => f x y).prod).prod

theorem listPairProduct_swap (f : α → β → M) (xs : List α) (ys : List β) :
    listPairProduct (fun y x => f x y) ys xs = listPairProduct f xs ys := by
  induction xs with
  | nil => simp [listPairProduct]
  | cons x xs ih =>
    simp only [listPairProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [List.prod_map_mul, ih]

theorem listPairProduct_mul (f g : α → β → M) (xs : List α) (ys : List β) :
    listPairProduct (fun x y => f x y * g x y) xs ys =
      listPairProduct f xs ys * listPairProduct g xs ys := by
  simp only [listPairProduct, List.prod_map_mul]

theorem listPairProduct_congr {f g : α → β → M} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y = g x y) :
    listPairProduct f xs ys = listPairProduct g xs ys := by
  unfold listPairProduct
  congr 1
  refine List.map_congr_left fun x hx => ?_
  congr 1
  exact List.map_congr_left fun y hy => h x hx y hy

theorem listPairProduct_map (f : γ → δ → M) (φ : α → γ) (ψ : β → δ) (xs : List α)
    (ys : List β) :
    listPairProduct f (xs.map φ) (ys.map ψ) = listPairProduct (fun x y => f (φ x) (ψ y)) xs ys := by
  simp only [listPairProduct, List.map_map, Function.comp_def]

private theorem prod_map_flatMap' (u : List α) (g : α → List β) (f : β → M) :
    ((u.flatMap g).map f).prod = (u.map fun a => ((g a).map f).prod).prod := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

theorem listPairProduct_flatMap (f : γ → δ → M) (g : α → List γ) (h : β → List δ)
    (xs : List α) (ys : List β) :
    listPairProduct f (xs.flatMap g) (ys.flatMap h) =
      listPairProduct (fun x y => listPairProduct f (g x) (h y)) xs ys := by
  unfold listPairProduct
  rw [prod_map_flatMap']
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp_rw [prod_map_flatMap']
  exact (listPairProduct_swap (fun c y => ((h y).map fun d => f c d).prod) (g x) ys).symm

end ListPairs

/-! ## Normalizing scalars of lists of real blocks -/

section RealScalars

open RealSwapRefinement

open private pairL_den_ne_zero from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteRefinedSwapScalars

local notation "PS" => realParameterSystem
local notation "dual" => Langlands.Global.RankinSelbergGlobal.RealLocalJacquet.dualBlock

/-- The normalizing scalar of two lists of real blocks at `z`: the product of the single-block
scalars `RealSwapRefinement.swapScalar a x y z` over all pairs of entries. -/
def realListSwapScalar (a : ℝˣ) (xs ys : List RealBlock) (z : ℂ) : ℂ :=
  listPairProduct (fun x y => swapScalar a x y z) xs ys

theorem realListSwapScalar_singleton (a : ℝˣ) (x y : RealBlock) (z : ℂ) :
    realListSwapScalar a [x] [y] z = swapScalar a x y z := by
  simp [realListSwapScalar, listPairProduct]

/-- The reciprocal pair `L`-factor of a list against the duals of a list is the product over
all pairs of entries. -/
theorem realPairLFactor_map_dual_denominator (xs ys : List RealBlock) (w : ℂ) :
    (realPairLFactor xs (ys.map dual)).denominator w =
      ∏ i : Fin xs.length, ∏ j : Fin ys.length,
        (realPairLFactor [xs[i.1]] [dual ys[j.1]]).denominator w := by
  have hx : List.ofFn (fun i : Fin xs.length => xs[i.1]) = xs :=
    List.ext_getElem (by simp) (by simp)
  have hy : List.ofFn (fun j : Fin ys.length => dual ys[j.1]) = ys.map dual :=
    List.ext_getElem (by simp) (by simp)
  have h := realPairLFactor_ofFn_denominator (fun i : Fin xs.length => xs[i.1])
    (fun j : Fin ys.length => dual ys[j.1]) w
  rwa [hx, hy] at h

/-- The pair `ε`-factor of a list against the duals of a list is the product over all pairs of
entries. -/
theorem realPairEpsilon_map_dual (xs ys : List RealBlock) (a : ℝˣ) (z : ℂ) :
    (realParameterSystem.pairEpsilon xs (ys.map dual) a z : ℂ) =
      ∏ i : Fin xs.length, ∏ j : Fin ys.length,
        (realParameterSystem.pairEpsilon [xs[i.1]] [dual ys[j.1]] a z : ℂ) := by
  have hx : List.ofFn (fun i : Fin xs.length => xs[i.1]) = xs :=
    List.ext_getElem (by simp) (by simp)
  have hy : List.ofFn (fun j : Fin ys.length => dual ys[j.1]) = ys.map dual :=
    List.ext_getElem (by simp) (by simp)
  have h := realPairEpsilon_ofFn (fun i : Fin xs.length => xs[i.1])
    (fun j : Fin ys.length => dual ys[j.1]) a z
  rwa [hx, hy] at h

/-- The ratio of the factors of one inverted pair of lists is the list scalar. -/
theorem realListSwapScalar_eq (a : ℝˣ) (xs ys : List RealBlock) (z : ℂ) :
    (realPairLFactor xs (ys.map dual)).denominator z * (realParameterSystem.pairEpsilon xs (ys.map dual) a z : ℂ) /
        (realPairLFactor xs (ys.map dual)).denominator (1 + z) =
      realListSwapScalar a xs ys z := by
  rw [realPairLFactor_map_dual_denominator, realPairLFactor_map_dual_denominator,
    realPairEpsilon_map_dual, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
    realListSwapScalar, listPairProduct, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [swapScalar]
  ring

/-- The ratio `normalizingDenominator / normalizingNumerator` for lists of real blocks is the
product of the list scalars over the inversions. -/
theorem normalizingRatio_eq_prod {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List RealBlock)
    (a : ℝˣ) (s : Fin m → ℂ) :
    normalizingDenominator PS σ ds a s / normalizingNumerator PS σ ds s =
      ∏ ij ∈ permutationInversions m σ,
        realListSwapScalar a (ds ij.1) (ds ij.2) (s ij.1 - s ij.2) := by
  unfold normalizingDenominator normalizingNumerator
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [← realListSwapScalar_eq, add_sub_assoc]
  rfl

/-- The ordered characters of a real block have the imaginary part of the block exponent. -/
theorem realBlockCharacters_exponent_im {x : RealBlock} {c : RealCharacterData}
    (hc : c ∈ realBlockCharacters x) :
    c.exponent.im = (realBlockComplexExponent x).im := by
  cases x with
  | character y =>
    simpa [realBlockCharacters, realBlockComplexExponent] using
      congrArg (fun y : RealCharacterData => y.exponent.im) (List.mem_singleton.mp hc)
  | induced y =>
    simp only [realBlockCharacters, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;>
      simp [realBlockComplexExponent, RealTemperedForm.cLow, RealTemperedForm.cHigh,
        RealJacquetFrobenius.charData]

/-- **Pair identity.** At nonreal effective differences, refining two lists of real blocks with
positive weights to their ordered characters preserves the product of the list scalars of the
pair and of the reversed pair. -/
theorem realListSwapScalar_refine (a : ℝˣ) (xs ys : List RealBlock)
    (hxs : ∀ d, RealBlock.induced d ∈ xs → 0 < d.weight)
    (hys : ∀ d, RealBlock.induced d ∈ ys → 0 < d.weight) (z : ℂ)
    (hz : ∀ x ∈ xs, ∀ y ∈ ys, (difference x y z).im ≠ 0) :
    realListSwapScalar a ((xs.flatMap realBlockCharacters).map RealBlock.character)
        ((ys.flatMap realBlockCharacters).map RealBlock.character) z *
      realListSwapScalar a ((ys.flatMap realBlockCharacters).map RealBlock.character)
        ((xs.flatMap realBlockCharacters).map RealBlock.character) (-z) =
    realListSwapScalar a xs ys z * realListSwapScalar a ys xs (-z) := by
  have h₁ : realListSwapScalar a ys xs (-z) =
      listPairProduct (fun x y => swapScalar a y x (-z)) xs ys :=
    listPairProduct_swap (fun x y => swapScalar a y x (-z)) xs ys
  have h₂ : realListSwapScalar a ((ys.flatMap realBlockCharacters).map RealBlock.character)
        ((xs.flatMap realBlockCharacters).map RealBlock.character) (-z) =
      listPairProduct (fun c f => swapScalar a (.character f) (.character c) (-z))
        (xs.flatMap realBlockCharacters) (ys.flatMap realBlockCharacters) := by
    rw [realListSwapScalar, listPairProduct_map]
    exact listPairProduct_swap (fun c f => swapScalar a (.character f) (.character c) (-z)) _ _
  rw [h₁, h₂, realListSwapScalar, listPairProduct_map, ← listPairProduct_mul,
    realListSwapScalar, ← listPairProduct_mul, listPairProduct_flatMap]
  refine listPairProduct_congr fun x hx y hy => ?_
  exact swapScalar_refine a x y (fun d hd => hxs d (hd ▸ hx)) (fun d hd => hys d (hd ▸ hy)) z
    (hz x hx y hy)

/-- Both cleared normalizing factors for lists of real blocks are nonzero if all effective
differences of entries of inverted pairs are nonreal. -/
theorem normalizingFactors_ne_zero_of_nonreal_lists (a : ℝˣ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List RealBlock) (s : Fin m → ℂ)
    (hs : ∀ ij ∈ permutationInversions m σ, ∀ x ∈ ds ij.1, ∀ y ∈ ds ij.2,
      (difference x y (s ij.1 - s ij.2)).im ≠ 0) :
    normalizingNumerator PS σ ds s ≠ 0 ∧ normalizingDenominator PS σ ds a s ≠ 0 := by
  have hL (ij : Fin m × Fin m) (hij : ij ∈ permutationInversions m σ) (w : ℂ)
      (hw : w.im = (s ij.1 - s ij.2).im) :
      (realPairLFactor (ds ij.1) ((ds ij.2).map dual)).denominator w ≠ 0 := by
    rw [realPairLFactor_map_dual_denominator]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    apply pairL_den_ne_zero
    have h := hs ij hij _ (List.getElem_mem i.2) _ (List.getElem_mem j.2)
    simpa only [difference, Complex.add_im, Complex.sub_im, hw] using h
  constructor
  · unfold normalizingNumerator
    refine Finset.prod_ne_zero_iff.mpr fun ij hij => hL ij hij _ ?_
    simp [Complex.add_im, Complex.sub_im]
  · unfold normalizingDenominator
    exact Finset.prod_ne_zero_iff.mpr fun ij hij =>
      mul_ne_zero (hL ij hij _ rfl) (Units.ne_zero _)

variable {n : ℕ} {B : BlockShape n}

/-- The normalizing ratio of the singleton refinement for the ordered characters `cs i` of the
blocks is the product of the list scalars of the character lists over the inversions of `σ`. -/
theorem normalizationRatio_refinement_eq (a : ℝˣ) (σ : Equiv.Perm (Fin B.length))
    (cs : Fin B.length → List RealCharacterData) (hlen : ∀ k, (cs k).length = B.size k)
    (s : Fin B.length → ℂ) :
    normalizationRatio a (singletonPermutation B σ)
        (fun p => RealBlock.character
          (realRefinementCharacter cs hlen (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2))
        (singletonParameter B s) =
      ∏ ij ∈ permutationInversions B.length σ,
        realListSwapScalar a ((cs ij.1).map RealBlock.character)
          ((cs ij.2).map RealBlock.character) (s ij.1 - s ij.2) := by
  have hsymm (i : Fin B.length) (q : Fin (B.size i)) :
      B.indexEquiv.symm (B.index i q) = ⟨i, q⟩ :=
    B.indexEquiv.symm_apply_apply ⟨i, q⟩
  have hIndex (i : Fin B.length) (q : Fin (B.size i)) :
      singletonParameter B s (B.index i q) = s i := by
    unfold singletonParameter coordinateBlock
    rw [hsymm]
  have hrc (i : Fin B.length) (q : Fin (B.size i)) :
      realRefinementCharacter cs hlen (B.indexEquiv.symm (B.index i q)).1
        (B.indexEquiv.symm (B.index i q)).2 = realRefinementCharacter cs hlen i q := by
    rw [hsymm]
  rw [normalizationRatio, normalizingRatio_eq_prod, prod_singletonPermutation_inversions]
  refine Finset.prod_congr rfl fun ij _ => ?_
  simp only [hIndex, hrc]
  rw [← ofFn_realRefinementCharacter cs hlen ij.1, ← ofFn_realRefinementCharacter cs hlen ij.2]
  simp only [realListSwapScalar, listPairProduct, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Both cleared normalizing factors of the singleton refinement for the ordered characters of
lists of real blocks are nonzero if all effective differences of entries of inverted pairs of
blocks are nonreal. -/
theorem refinementNormalizingFactors_ne_zero (a : ℝˣ) (σ : Equiv.Perm (Fin B.length))
    (dss : Fin B.length → List RealBlock)
    (hlen : ∀ k, ((dss k).flatMap realBlockCharacters).length = B.size k) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, ∀ x ∈ dss ij.1, ∀ y ∈ dss ij.2,
      (difference x y (s ij.1 - s ij.2)).im ≠ 0) :
    let e := fun p : Fin n => RealBlock.character (realRefinementCharacter
      (fun k => (dss k).flatMap realBlockCharacters) hlen (B.indexEquiv.symm p).1
        (B.indexEquiv.symm p).2)
    normalizingNumerator PS (singletonPermutation B σ) (fun l => [e l]) (singletonParameter B s) ≠
        0 ∧
      normalizingDenominator PS (singletonPermutation B σ) (fun l => [e l]) a
        (singletonParameter B s) ≠ 0 := by
  intro e
  refine normalizingFactors_ne_zero_of_nonreal a _ e _ fun pq hpq => ?_
  have hco := (mem_singletonPermutation_inversions_iff B σ pq.1 pq.2).mp hpq
  have hmem (p : Fin n) : ∃ x ∈ dss (B.indexEquiv.symm p).1,
      realRefinementCharacter (fun k => (dss k).flatMap realBlockCharacters) hlen
        (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 ∈ realBlockCharacters x :=
    List.mem_flatMap.mp (List.get_mem _ _)
  obtain ⟨x, hx, hcx⟩ := hmem pq.1
  obtain ⟨y, hy, hcy⟩ := hmem pq.2
  have h := hs _ hco x hx y hy
  have e₁ : (realBlockComplexExponent (e pq.1)).im = (realBlockComplexExponent x).im :=
    realBlockCharacters_exponent_im hcx
  have e₂ : (realBlockComplexExponent (e pq.2)).im = (realBlockComplexExponent y).im :=
    realBlockCharacters_exponent_im hcy
  simp only [difference, Complex.add_im, Complex.sub_im, e₁, e₂] at h ⊢
  exact h

end RealScalars

end Langlands.NormalizedIntertwining.Archimedean
