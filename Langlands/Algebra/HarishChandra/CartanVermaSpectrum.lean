import Langlands.Algebra.HarishChandra.CartanVermaSpecialization

/-! # Central values of a finite sum of twisted Verma traces -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem exists_cartanWord_of_fixedLetters (a : Fin B.n → ℂ)
    (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)
    (l : List (Fin B.n)) (hl : ∀ i ∈ l, a i = 1) :
    ∃ w : List H, w.map (fun h : H => ι (h : L)) = l.map (fun i => ι (B.b i)) := by
  let w : List H := l.attach.map fun i => ⟨B.b i.val, (B.zero _ (ha _ (hl _ i.property))).1⟩
  refine ⟨w, ?_⟩
  calc
    _ = (l.attach.map Subtype.val).map (fun i => ι (B.b i)) := by
      simp only [w, List.map_map, Function.comp_def]
    _ = _ := by rw [List.attach_map_subtype_val]

variable (hab : IsLieAbelian H) (a : Fin B.n → ℂ)
    (twist : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
    (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i))
    (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)

include twist hH hF ha in
private theorem highestWeightVermaTrace_mem_range (ν : H →ₗ[ℂ] ℂ) (z : U) :
    B.highestWeightVermaTrace hab ν a z ∈ augmentationLocalizationToHahn.range := by
  let q := fun i : Fin B.n => localizedMonomial (-realWeight B.w X i) (a i)
  have hq (i : Fin B.n) : q i = 1 ∨ IsUnit (1 - q i) := by
    by_cases hi : a i = 1
    · left
      simp [q, ha i hi, hi]
    · right
      exact IsUnit.of_mul_eq_one _ (one_sub_localizedMonomial_mul_localizedGeometricSum _ _ hi)
  have hcycle (i : Fin B.n) (v : U) :
      B.highestWeightVermaTrace hab ν a (ι (B.b i) * v) =
        augmentationLocalizationToHahn (q i) * B.highestWeightVermaTrace hab ν a (v * ι (B.b i)) := by
    simpa only [q, augmentationLocalizationToHahn_monomial] using
      B.highestWeightVermaTrace_ι_mul hab ν a twist hH hF i v
  refine twistedTrace_mem_range_of_fixed_words B.b augmentationLocalizationToHahn
    q (B.highestWeightVermaTrace hab ν a) hq hcycle ?_ z
  intro l hl
  have h (i : Fin B.n) (hi : i ∈ l) : a i = 1 := by
    simpa only [q, localizedAugmentation_monomial, map_one] using
      congrArg localizedAugmentation (hl i hi)
  obtain ⟨w, hw⟩ := B.exists_cartanWord_of_fixedLetters a ha l h
  have hneg (i : B.NegativeLetterIndex) : a i ≠ 1 := fun hi => (ne_of_lt i.2) (ha i hi)
  rw [← hw]
  exact ⟨_, B.augmentationLocalizationToHahn_vermaWordValue hab ν a hneg w⟩

private def localizedVermaTrace (ν : H →ₗ[ℂ] ℂ) : U →ₗ[ℂ] AugmentationLocalization :=
  let f := augmentationLocalizationToHahn.toLinearMap
  (LinearEquiv.ofInjective f augmentationLocalizationToHahn_injective).symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range f) (B.highestWeightVermaTrace hab ν a)
      (B.highestWeightVermaTrace_mem_range hab a twist hH hF ha ν))

@[simp]
private theorem augmentationLocalizationToHahn_localizedVermaTrace
    (ν : H →ₗ[ℂ] ℂ) (z : U) :
    augmentationLocalizationToHahn (B.localizedVermaTrace hab a twist hH hF ha ν z) =
      B.highestWeightVermaTrace hab ν a z := by
  simp only [localizedVermaTrace, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact LinearEquiv.ofInjective_symm_apply augmentationLocalizationToHahn.toLinearMap _

/-- The complex twisted trace obtained by augmenting a graded Verma trace at a regular twist. -/
def specializedVermaTrace (ν : H →ₗ[ℂ] ℂ) : U →ₗ[ℂ] ℂ :=
  localizedAugmentation.toLinearMap.comp (B.localizedVermaTrace hab a twist hH hF ha ν)

theorem specializedVermaTrace_ι_mul (ν : H →ₗ[ℂ] ℂ) (i : Fin B.n) (z : U) :
    B.specializedVermaTrace hab a twist hH hF ha ν (ι (B.b i) * z) =
      a i * B.specializedVermaTrace hab a twist hH hF ha ν (z * ι (B.b i)) := by
  let S := B.localizedVermaTrace hab a twist hH hF ha ν
  have he : S (ι (B.b i) * z) = localizedMonomial (-realWeight B.w X i) (a i) * S (z * ι (B.b i)) := by
    apply augmentationLocalizationToHahn_injective
    simp only [S, map_mul, augmentationLocalizationToHahn_localizedVermaTrace,
      augmentationLocalizationToHahn_monomial]
    exact B.highestWeightVermaTrace_ι_mul hab ν a twist hH hF i z
  change localizedAugmentation (S (ι (B.b i) * z)) = a i * localizedAugmentation (S (z * ι (B.b i)))
  simp only [he, map_mul, localizedAugmentation_monomial]

theorem specializedVermaTrace_cartanWord (ν : H →ₗ[ℂ] ℂ) (w : List H) :
    B.specializedVermaTrace hab a twist hH hF ha ν (w.map (fun h : H => ι (h : L))).prod =
      B.highestWeightVermaWordValue ν a w := by
  let S := B.localizedVermaTrace hab a twist hH hF ha ν
  have hneg (i : B.NegativeLetterIndex) : a i ≠ 1 := fun hi => (ne_of_lt i.2) (ha i hi)
  have he : S (w.map (fun h : H => ι (h : L))).prod = B.localizedVermaWordValue ν a hneg w := by
    apply augmentationLocalizationToHahn_injective
    simp only [S, augmentationLocalizationToHahn_localizedVermaTrace,
      B.augmentationLocalizationToHahn_vermaWordValue hab]
  change localizedAugmentation (S (w.map (fun h : H => ι (h : L))).prod) = _
  rw [he, B.localizedAugmentation_vermaWordValue]

include ha in
private theorem eq_of_compactCartanWordValues (T S : U →ₗ[ℂ] ℂ)
    (hT : ∀ i (z : U), T (ι (B.b i) * z) = a i * T (z * ι (B.b i)))
    (hS : ∀ i (z : U), S (ι (B.b i) * z) = a i * S (z * ι (B.b i)))
    (hw : ∀ w : List H, T (w.map (fun h : H => ι (h : L))).prod =
      S (w.map (fun h : H => ι (h : L))).prod) :
    T = S := by
  let φ := (AlgHom.id ℂ ℂ).prod (AlgHom.id ℂ ℂ)
  have hcycle (i : Fin B.n) (z : U) :
      (T.prod S) (ι (B.b i) * z) = φ (a i) * (T.prod S) (z * ι (B.b i)) := Prod.ext (hT i z) (hS i z)
  have hq (i : Fin B.n) : a i = 1 ∨ IsUnit (1 - a i) := by
    by_cases hi : a i = 1
    · exact Or.inl hi
    · exact Or.inr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hi)))
  have hfixed (l : List (Fin B.n)) (hl : ∀ i ∈ l, a i = 1) :
      (T.prod S) (l.map (fun i => ι (B.b i))).prod ∈ φ.range := by
    obtain ⟨w, he⟩ := B.exists_cartanWord_of_fixedLetters a ha l hl
    rw [← he]
    refine ⟨T (w.map (fun h : H => ι (h : L))).prod, ?_⟩
    exact Prod.ext rfl (hw w)
  apply LinearMap.ext
  intro z
  obtain ⟨r, hr⟩ := twistedTrace_mem_range_of_fixed_words B.b φ a (T.prod S) hq hcycle hfixed z
  change (r, r) = (T z, S z) at hr
  exact (Prod.mk.inj hr).1.symm.trans (Prod.mk.inj hr).2

variable [FiniteDimensional ℂ L]

include hab twist hH hF ha in
/-- For a finite Cartan word expansion, a central value is the sum of the
empty-word values multiplied by their respective Verma central scalars. -/
theorem central_value_eq_sum_of_vermaWordValues (hC : IsSplitCartan H)
    (hX : IsRealRegular H X) {J : Type*} [Fintype J] (ν : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ)
    (T : U →ₗ[ℂ] ℂ)
    (hT : ∀ i (z : U), T (ι (B.b i) * z) = a i * T (z * ι (B.b i)))
    (hw : ∀ w : List H, T (w.map (fun h : H => ι (h : L))).prod =
      ∑ j, κ j * B.highestWeightVermaWordValue (ν j) a w) (z : Subalgebra.center ℂ U) :
    T (z : U) = ∑ j, highestWeightVermaCentralCharacter hC hX (ν j) z *
      (κ j * B.highestWeightVermaWordValue (ν j) a []) := by
  let S := fun j => B.specializedVermaTrace hab a twist hH hF ha (ν j)
  have hcycle (j : J) (i : Fin B.n) (v : U) :
      S j (ι (B.b i) * v) = a i * S j (v * ι (B.b i)) :=
    B.specializedVermaTrace_ι_mul hab a twist hH hF ha (ν j) i v
  have hword (j : J) (w : List H) : S j (w.map (fun h : H => ι (h : L))).prod =
      B.highestWeightVermaWordValue (ν j) a w :=
    B.specializedVermaTrace_cartanWord hab a twist hH hF ha (ν j) w
  have he : T = ∑ j, κ j • S j := by
    apply B.eq_of_compactCartanWordValues a ha _ _ hT
    · intro i v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcycle, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hword, hw]
  rw [he, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz := B.central_value_of_vermaWordValues hC hX hab (ν j) a twist hH hF ha
    1 (S j) (hcycle j) (fun w => by rw [one_mul, hword]) z
  have h₁ : S j 1 = B.highestWeightVermaWordValue (ν j) a [] := hword j []
  simp only [LinearMap.smul_apply, hz, h₁, smul_eq_mul]
  ring

end Langlands.Algebra.HarishChandra.SortedWeightBasis
