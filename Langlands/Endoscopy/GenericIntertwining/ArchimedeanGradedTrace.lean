import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularPositions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Recovering graded characters from traces on a product monoid -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean ArchimedeanFactors
open scoped Classical NNReal

namespace ArchimedeanFactors.GradedTrace

variable {W : Type*} [Monoid W]

/-- A power of the extra variable records the degree of a character. -/
def encode (p : ℕ+ × (W →* ℂ)) : ℝ × W →* ℂ where
  toFun x := (x.1 : ℂ) ^ p.1.val * p.2 x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Complex.ofReal_mul, mul_pow, map_mul]
    ring

theorem encode_injective : Function.Injective (encode (W := W)) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have he := DFunLike.congr_fun h (2, 1)
    simp [encode] at he
    apply pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    change (2 : ℝ) ^ p.1.val = 2 ^ q.1.val
    exact_mod_cast he
  · ext w
    simpa [encode] using DFunLike.congr_fun h (1, w)

private def term (p : ℕ+ × (W →* ℂ)) : ℝ × W → ℂ := encode p

private def coefficients :
    (ℝ × W → ℂ) →ₗ[ℂ] ((ℕ+ × (W →* ℂ)) →₀ ℂ) :=
  (Finsupp.linearCombination ℂ term).leftInverse

private theorem coefficients_term (p : ℕ+ × (W →* ℂ)) :
    coefficients (term p) = Finsupp.single p 1 := by
  have hi : LinearIndependent ℂ (term (W := W)) :=
    (linearIndependent_monoidHom (ℝ × W) ℂ).comp encode encode_injective
  have h := LinearMap.leftInverse_apply_of_inj (linearIndependent_iff_ker.mp hi)
    (Finsupp.single p (1 : ℂ))
  rw [Finsupp.linearCombination_single, one_smul] at h
  exact h

/-- The trace of a graded list of lines. Multiplicities are retained. -/
def eval (xs : List (ℕ+ × (W →* ℂ))) (t : ℝ) (w : W) : ℂ :=
  (xs.map fun p => (t : ℂ) ^ p.1.val * p.2 w).sum

private theorem sum_apply (xs : List (ℕ+ × (W →* ℂ))) (t : ℝ) (w : W) :
    (xs.map term).sum (t,w) = eval xs t w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    rfl

private theorem coefficient_eq_count (xs : List (ℕ+ × (W →* ℂ))) (p : ℕ+ × (W →* ℂ)) :
    coefficients (xs.map term).sum p = (xs.count p : ℂ) := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply, coefficients_term, ih]
    by_cases h : q = p
    · subst q
      simp [add_comm]
    · simp [h]

theorem perm {xs ys : List (ℕ+ × (W →* ℂ))}
    (h : ∀ t w, eval xs t w = eval ys t w) : xs.Perm ys := by
  have he : (xs.map term).sum = (ys.map term).sum := by
    funext ⟨t,w⟩
    rw [sum_apply, sum_apply, h]
  apply List.perm_iff_count.mpr
  intro p
  apply Nat.cast_injective (R := ℂ)
  rw [← coefficient_eq_count, ← coefficient_eq_count, he]

private theorem lift_perm {I J K T : Type*} {xs : List I} {ys : List J}
    {a : I → K} {b : J → K} {f : I → T} {g : J → T}
    (hp : (xs.map a).Perm (ys.map b))
    (hf : ∀ i ∈ xs, ∀ j ∈ ys, a i = b j → f i = g j) :
    (xs.map f).Perm (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
    have hy := hp.length_eq
    simp at hy
    have : ys = [] := List.length_eq_zero_iff.mp hy.symm
    subst ys
    exact .refl _
  | cons x xs ih =>
    have hx := hp.mem_iff.mp (List.mem_map_of_mem (f := a) (show x ∈ x :: xs from List.mem_cons_self))
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    have hxy := hf x (by simp) y hy he.symm
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hy
    have hm : (l ++ y :: r).Perm (y :: (l ++ r)) := List.perm_middle
    refine List.Perm.trans ?_ (hm.map g).symm
    rw [List.map_cons, List.map_cons, hxy]
    apply List.Perm.cons
    apply ih
    · have h' := hp.trans (hm.map b)
      rw [List.map_cons, List.map_cons, he] at h'
      exact List.Perm.cons_inv h'
    · intro i hi j hj
      exact hf i (by simp [hi]) j (by simpa only [List.mem_append, List.mem_cons] using
        (show j ∈ l ∨ j = y ∨ j ∈ r from (List.mem_append.mp hj).imp_right Or.inr))

theorem map_perm {I J T : Type*} {xs : List I} {ys : List J}
    (a : I → ℕ+ × (W →* ℂ)) (b : J → ℕ+ × (W →* ℂ)) {f : I → T} {g : J → T}
    (h : ∀ t w, eval (xs.map a) t w = eval (ys.map b) t w)
    (hf : ∀ i ∈ xs, ∀ j ∈ ys, a i = b j → f i = g j) :
    (xs.map f).Perm (ys.map g) :=
  lift_perm (perm h) hf

end ArchimedeanFactors.GradedTrace

namespace SmoothModel.Wall.Position

open ArchimedeanClassical.RelativeGrading GradedTrace

/-- The degree and the polar tests of a complex line in a wall. -/
def ReadsComplex (p : Position) (d : ℕ+) (v : ComplexWeil →* ℂ) : Prop :=
  p.slope = d.val ∧
  (∀ t : ℝ, v (radialUnit t) = Complex.exp ((t : ℂ) * (2 * p.offset))) ∧
  ∃ k : ℤ, p.type = .inr k.natAbs ∧
    ∀ z : ComplexWeil, ‖(z : ℂ)‖ = 1 → v z = (z : ℂ) ^ k

/-- Trace polynomial of a list of complex Weil blocks. -/
def complexTrace (xs : List (ℕ+ × ComplexBlocks)) (t : ℝ) (w : ComplexWeil) : ℂ :=
  (xs.map fun x => (t : ℂ) ^ x.1.val *
    (x.2.blocks.map fun χ => (χ.character w : ℂ)).sum).sum

private def lines (xs : List (ℕ+ × ComplexBlocks)) : List (ℕ+ × ComplexCharacterData) :=
  xs.flatMap fun x => x.2.blocks.map fun χ => (x.1, χ)

private def asCharacter (x : ℕ+ × ComplexCharacterData) : ℕ+ × (ComplexWeil →* ℂ) :=
  (x.1, (Units.coeHom ℂ).comp x.2.character.toMonoidHom)

private def asPosition (x : ℕ+ × ComplexCharacterData) : Position :=
  angular x.1.val 0 x.2

private theorem eval_lines (xs : List (ℕ+ × ComplexBlocks)) (t : ℝ) (w : ComplexWeil) :
    eval ((lines xs).map asCharacter) t w = complexTrace xs t w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [complexTrace, eval, lines, List.flatMap_cons, List.map_append, List.map_cons,
      List.sum_cons, List.sum_append] at ih ⊢
    rw [ih]
    congr 1
    generalize x.2.blocks = ds
    induction ds with
    | nil => simp
    | cons χ ds hd =>
      simp only [List.map_cons, List.sum_cons, mul_add, hd]
      rfl

private theorem expansion_lines (xs : List (ℕ+ × ComplexBlocks)) :
    Expansion 1 0 (WallSpectrum.complex 1 1 one_pos xs) ((lines xs).map asPosition) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have he := Expansion.cons x.1 (Term.complex (c := 1) (hc := one_pos) x.2) ih
    simpa only [lines, List.flatMap_cons, List.map_append, List.map_map, Function.comp_def,
      mul_one, mul_zero, asPosition, WallSpectrum.complex, List.map_cons] using he

private theorem position_eq {x : ℕ+ × ComplexCharacterData} {p : Position}
    (h : p.ReadsComplex (asCharacter x).1 (asCharacter x).2) : asPosition x = p := by
  obtain ⟨hs, hr, k, ht, hk⟩ := h
  have he := (exponent_eq_iff x.2 p.offset).mpr hr
  have hw : x.2.weight = k := weight_of_values hk
  obtain ⟨b, a, s⟩ := p
  change a = x.1.val at hs
  change b = .inr k.natAbs at ht
  change x.2.exponent = s at he
  simp only [asPosition, angular, ht, hs, hw, he, zero_add]

/-- Equality of traces, including the degrees, gives the outer expansion
in any order on the refined lines. -/
theorem expansion_of_complexTrace {I : Type*} (xs : List (ℕ+ × ComplexBlocks)) (ys : List I)
    (d : I → ℕ+) (v : I → ComplexWeil →* ℂ) (p : I → Position)
    (h : ∀ t w, complexTrace xs t w = (ys.map fun i => (t : ℂ) ^ (d i).val * v i w).sum)
    (hp : ∀ i ∈ ys, (p i).ReadsComplex (d i) (v i)) :
    Expansion 1 0 (WallSpectrum.complex 1 1 one_pos xs) (ys.map p) := by
  refine (expansion_lines xs).perm
    (map_perm asCharacter (fun i => (d i, v i)) ?_ ?_)
  · intro t w
    rw [eval_lines, h]
    simp only [eval, List.map_map, Function.comp_def]
  · intro x _ i hi he
    apply position_eq
    rw [he]
    exact hp i hi

end SmoothModel.Wall.Position
end Langlands.Endoscopy.GenericIntertwining
