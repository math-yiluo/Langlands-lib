import Langlands.Endoscopy.Weighted.FacetToralApartment

/-! # Descent of coefficients in a finite system of valuation bounds -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

namespace TameCoefficients

variable {K J I : Type*} [Field K]

/-- Projection along the column `x` by eliminating the entry in row `j`
when `x j ≠ 0`. -/
def eliminate (x : J → K) (j : J) : (J → K) →ₗ[K] (J → K) where
  toFun y := y - (y j / x j) • x
  map_add' y z := by
    simp only [Pi.add_apply, add_div, add_smul]
    abel
  map_smul' c y := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      smul_sub, smul_smul]

theorem eliminate_self (x : J → K) {j : J} (hj : x j ≠ 0) :
    eliminate x j x = 0 := by
  change x - (x j / x j) • x = 0
  rw [div_self hj, one_smul, sub_self]

theorem eliminate_mem (E : Subfield K) {x y : J → K} (hx : ∀ j, x j ∈ E)
    (hy : ∀ j, y j ∈ E) (j k : J) : eliminate x j y k ∈ E :=
  E.sub_mem (hy k) (E.mul_mem (E.div_mem (hy j) (hx j)) (hx k))

/-- Choose a pivot depending on `y` so that elimination does not decrease
the valuation of any entry of `y`. -/
theorem exists_pivot [Finite J] (ν : AddValuation K (WithTop ℝ))
    (x y : J → K) (hx : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ k, ν (y k) ≤ ν (eliminate x j y k) := by
  have h : {k | x k ≠ 0}.Nonempty := by
    by_contra hn
    exact hx (funext fun k => Classical.byContradiction fun hk => hn ⟨k, hk⟩)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image _ (fun k => ν (y k / x k))
    (Set.toFinite _) h
  refine ⟨j, hj, fun k => ?_⟩
  change ν (y k) ≤ ν (y k - (y j / x j) * x k)
  refine (le_min le_rfl ?_).trans (ν.map_sub _ _)
  by_cases hk : x k = 0
  · simp [hk]
  have he := add_le_add (hmax k hk) (le_refl (ν (x k)))
  simpa only [← AddValuation.map_mul, div_mul_cancel₀ _ hk] using he

/-- In a finite system of coordinatewise valuation bounds, a feasible
linear combination of columns defined over `E` can be chosen over `E`. -/
theorem exists_coefficients [Finite J] (ν : AddValuation K (WithTop ℝ))
    (E : Subfield K) (q : J → WithTop ℝ) (H : J → K) (X : I → J → K)
    (s : Finset I) (c : I → K) (hH : ∀ j, H j ∈ E)
    (hX : ∀ i ∈ s, ∀ j, X i j ∈ E)
    (h : ∀ j, q j ≤ ν ((H + ∑ i ∈ s, c i • X i) j)) :
    ∃ b : I → K, (∀ i, b i ∈ E) ∧ ∀ j, q j ≤ ν ((H + ∑ i ∈ s, b i • X i) j) := by
  classical
  induction s using Finset.induction_on generalizing H X with
  | empty => exact ⟨fun _ => 0, fun _ => E.zero_mem, by simpa using h⟩
  | insert i s hi ih =>
    have hs (l) (hl : l ∈ s) := hX l (Finset.mem_insert_of_mem hl)
    by_cases hx : X i = 0
    · simp only [Finset.sum_insert hi, hx, smul_zero, zero_add] at h ⊢
      exact ih H X hH hs h
    let Y := H + ∑ l ∈ insert i s, c l • X l
    obtain ⟨j, hj, hjY⟩ := exists_pivot ν (X i) Y hx
    let P := eliminate (X i) j
    have hP : P (X i) = 0 := eliminate_self _ hj
    have hproj : ∀ k, q k ≤ ν ((P H + ∑ l ∈ s, c l • P (X l)) k) := by
      intro k
      have he : q k ≤ ν (P Y k) := (h k).trans (hjY k)
      simpa only [Y, Finset.sum_insert hi, map_add, map_sum, map_smul, hP, smul_zero,
        zero_add] using he
    have hiE := hX i (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hbounds⟩ := ih (P H) (fun l => P (X l))
      (eliminate_mem E hiE hH j) (fun l hl => eliminate_mem E hiE (hs l hl) j) hproj
    let Z := H + ∑ l ∈ s, b l • X l
    have hZ : Z j ∈ E := by
      simp only [Z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact E.add_mem (hH j) (E.sum_mem fun l hl => E.mul_mem (hb l) (hs l hl j))
    let a := -(Z j / X i j)
    refine ⟨Function.update b i a, ?_, ?_⟩
    · intro l
      by_cases hl : l = i
      · subst l
        rw [Function.update_self]
        exact E.neg_mem (E.div_mem hZ (hiE j))
      · rw [Function.update_of_ne hl]
        exact hb l
    · have he : H + ∑ l ∈ insert i s, Function.update b i a l • X l = P Z := by
        have es : ∑ l ∈ s, Function.update b i a l • X l = ∑ l ∈ s, b l • X l := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
        rw [Finset.sum_insert hi, Function.update_self, es, add_comm (a • X i), ← add_assoc]
        change Z + -(Z j / X i j) • X i = Z - (Z j / X i j) • X i
        rw [neg_smul, sub_eq_add_neg]
      rw [he]
      simpa only [Z, map_add, map_sum, map_smul] using hbounds

end TameCoefficients

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

local notation "Ω" => SeparableClosure F
local notation "V" => Additive (lieKernel M.G Ω)

/-- A tame presentation permits descent of coefficients in a translate
of a span of fixed vectors subject to a prescribed depth bound. -/
theorem Chart.HasTamePresentation.exists_tame_coefficients {L : ℚ → V → Prop}
    (h : M.HasTamePresentation L) {I : Type*} (H : V) (X : I → V) (s : Finset I)
    (c : I → Ω) (hH : ∀ σ ∈ B.tameField.fixingSubgroup, σ • H = H)
    (hX : ∀ i ∈ s, ∀ σ ∈ B.tameField.fixingSubgroup, σ • X i = X i)
    {d : ℚ} (hL : L d (H + ∑ i ∈ s, c i • X i)) :
    ∃ b : I → Ω, (∀ i ∈ s, b i ∈ B.tameField) ∧ L d (H + ∑ i ∈ s, b i • X i) := by
  obtain ⟨J, _, q, f, _, hf, hiff⟩ := h
  let T := LinearMap.pi f
  let ν := LocalField.algebraicExtensionAddValuation F Ω
  let w (j : J) : WithTop ℝ := ((d - q j : ℚ) : ℝ)
  have hb : ∀ j, w j ≤ ν ((T H + ∑ i ∈ s, c i • T (X i)) j) := by
    have ht : ∀ j, w j ≤ ν (T (H + ∑ i ∈ s, c i • X i) j) := (hiff _ _).mp hL
    simpa only [map_add, map_sum, map_smul] using ht
  obtain ⟨b, hmem, hb'⟩ := TameCoefficients.exists_coefficients ν B.tameField.toSubfield w
    (T H) (fun i => T (X i)) s c (hf _ hH)
    (fun i hi => hf _ (hX i hi)) hb
  refine ⟨b, fun i _ => hmem i, (hiff _ _).mpr ?_⟩
  change ∀ j, w j ≤ ν (T (H + ∑ i ∈ s, b i • X i) j)
  simpa only [map_add, map_sum, map_smul] using hb'

end Langlands.Endoscopy.Weighted.Facet
