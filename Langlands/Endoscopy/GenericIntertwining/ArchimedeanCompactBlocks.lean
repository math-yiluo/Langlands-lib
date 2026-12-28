import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGrades
import Langlands.LocalFactor.ArchimedeanPresentationExistence
import Langlands.LocalFactor.ArchimedeanRestriction

/-! # Tempered blocks from Weil representations with relatively compact image -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean

universe u

private def BoundedCoeffs {G : Type} [Group G] (A : FiniteRepresentation.{0,0,u} ℂ G) : Prop :=
  ∀ (x : A) (φ : A →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ g, ‖φ (A.representation g x)‖ ≤ C

private theorem bounded_model {G : Type} [Group G] {A : FiniteRepresentation.{0,0,0} ℂ G}
    {B : FiniteRepresentation.{0,0,u} ℂ G} (e : FiniteRepresentation.Equiv A B)
    (hB : B.HasRelativelyCompactImage) : BoundedCoeffs A := by
  intro x φ
  obtain ⟨C, h⟩ := bounded_of_hasRelativelyCompactImage hB (e x)
    (φ.comp e.toLinearEquiv.symm.toLinearMap)
  refine ⟨C, fun g => ?_⟩
  have he : e (A.representation g x) = B.representation g (e x) :=
    e.toIntertwiningMap.isIntertwining _ _ g x
  specialize h g
  rw [← he] at h
  change ‖φ (e.toLinearEquiv.symm (e.toLinearEquiv (A.representation g x)))‖ ≤ C at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

private theorem bounded_sum {G : Type} [Group G] (A B : FiniteRepresentation.{0,0,0} ℂ G)
    (h : BoundedCoeffs (FiniteRepresentation.sum A B)) : BoundedCoeffs A ∧ BoundedCoeffs B := by
  constructor
  · intro x φ
    exact h (x, 0) (φ.comp (LinearMap.fst ℂ A B))
  · intro x φ
    exact h (0, x) (φ.comp (LinearMap.snd ℂ A B))

private theorem imaginary (d : ComplexCharacterData) {C : ℝ}
    (h : ∀ z, ‖(d.character z : ℂ)‖ ≤ C) : d.exponent.re = 0 := by
  have le (z : ComplexWeil) : ‖(d.character z : ℂ)‖ ≤ 1 := by
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt
    have hb := h (z ^ n)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hb
    exact hn.not_ge hb
  let z : ComplexWeil := Units.mk0 (2 : ℂ) (by norm_num)
  have he : ‖(d.character z : ℂ)‖ = 1 := by
    refine le_antisymm (le z) ?_
    have hi := le z⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
    exact (inv_le_one₀ (norm_pos_iff.mpr (d.character z).ne_zero)).mp hi
  rw [d.character_eq] at he
  have hz : (z : ℂ) = 2 := rfl
  rw [hz, Complex.norm_ofNat, Complex.ofReal_ofNat, div_self (by norm_num : (2 : ℂ) ≠ 0),
    one_zpow, one_mul] at he
  have hn := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (2 * d.exponent)
  rw [Complex.ofReal_ofNat] at hn
  rw [hn, ← Real.rpow_zero 2] at he
  have he' := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp he
  simpa using he'

private theorem complex_imaginary (ds : List ComplexCharacterData)
    (h : BoundedCoeffs (complexModel ds).val) : ∀ d ∈ ds, d.exponent.re = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [complexModel_cons, continuousSum_val] at h
    obtain ⟨hd, hds⟩ := bounded_sum _ _ h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨C, hC⟩ := hd (1 : ℂ) (LinearMap.id (R := ℂ) (M := ℂ))
      refine imaginary e (C := C) fun z => ?_
      specialize hC z
      change ‖(e.character z : ℂ) * 1‖ ≤ C at hC
      simpa using hC
    · exact ih hds e he

private theorem real_imaginary (xs : List RealBlock)
    (h : BoundedCoeffs (realModel xs).val) : ∀ x ∈ xs, (exponent x).re = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [realModel_cons, continuousSum_val] at h
    obtain ⟨hx, hxs⟩ := bounded_sum _ _ h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · cases y with
      | character d =>
        rw [RealBlock.representation_character] at hx
        obtain ⟨C, hC⟩ := hx (1 : ℂ) (LinearMap.id (R := ℂ) (M := ℂ))
        refine imaginary d.complexRestriction (C := C) fun z => ?_
        specialize hC (RealWeil.ofComplex z)
        rw [realCharacter_ofComplex] at hC
        change ‖(d.character (complexNorm z) : ℂ) * 1‖ ≤ C at hC
        rw [mul_one] at hC
        exact hC
      | induced d =>
        change BoundedCoeffs d.realInducedRepresentation.val at hx
        obtain ⟨C, hC⟩ := hx ((1, 0) : ℂ × ℂ) (LinearMap.fst ℂ ℂ ℂ)
        refine imaginary d (C := C) fun z => ?_
        specialize hC (RealWeil.ofComplex z)
        rw [d.realInducedRepresentation_ofComplex] at hC
        change ‖(d.character z : ℂ) * 1‖ ≤ C at hC
        rwa [mul_one] at hC
    · exact ih hxs y hy

def ComplexBlocks.ofCompact {V : FiniteRepresentation.ContinuousObjects.{0,u} ComplexWeil}
    (P : ComplexPresentation V) (h : V.val.HasRelativelyCompactImage) : ComplexBlocks where
  blocks := P.blocks
  unitary := complex_imaginary _ (bounded_model P.intertwiner h)

def RealBlocks.ofCompact {V : FiniteRepresentation.ContinuousObjects.{0,u} RealWeil}
    (P : RealPresentation V) (h : V.val.HasRelativelyCompactImage) : RealBlocks where
  blocks := P.blocks
  unitary := real_imaginary _ (bounded_model P.intertwiner h)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
