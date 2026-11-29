import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.Covering.KazhdanPatterson.Torus
import Langlands.KTheory.ArchimedeanHilbertSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Piecewise

/-! # The determinant-sign twist of the real double cover -/

namespace Langlands.KazhdanPatterson

open KTheory (realQuadraticHilbertSymbol realQuadraticNegOne)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective sectionMap)
open Set Topology

attribute [local instance] trivialCoefficientAction

variable {r : ℕ}

/-- The real quadratic determinant twist is a continuous cocycle. -/
theorem continuous_realDeterminantTwist (c : ℤ) :
    Continuous (determinantTwist (r := r) realQuadraticHilbertSymbol c) := by
  classical
  let d : GeneralLinear r ℝ → ℝ := fun g => (GeneralLinear.determinant g : ℝˣ).val
  have hd : Continuous d := Units.continuous_val.comp GeneralLinear.determinantContinuous.continuous
  have hd0 (g : GeneralLinear r ℝ) : d g ≠ 0 := (GeneralLinear.determinant g).ne_zero
  let S : Set (GeneralLinear r ℝ × GeneralLinear r ℝ) := {p | d p.1 < 0 ∧ d p.2 < 0}
  have hS : IsClopen S := by
    refine ⟨?_, (isOpen_lt (hd.comp continuous_fst) continuous_const).inter
      (isOpen_lt (hd.comp continuous_snd) continuous_const)⟩
    rw [← isOpen_compl_iff]
    have hcompl : Sᶜ = {p | 0 < d p.1} ∪ {p | 0 < d p.2} := by
      ext p
      change ¬ (d p.1 < 0 ∧ d p.2 < 0) ↔ 0 < d p.1 ∨ 0 < d p.2
      have h₁ := hd0 p.1
      have h₂ := hd0 p.2
      simp only [not_and_or, not_lt]
      constructor
      · rintro (h | h)
        · exact Or.inl (lt_of_le_of_ne h h₁.symm)
        · exact Or.inr (lt_of_le_of_ne h h₂.symm)
      · exact Or.imp le_of_lt le_of_lt
    rw [hcompl]
    exact (isOpen_lt continuous_const (hd.comp continuous_fst)).union
      (isOpen_lt continuous_const (hd.comp continuous_snd))
  have hfun : (determinantTwist (r := r) realQuadraticHilbertSymbol c :
      GeneralLinear r ℝ × GeneralLinear r ℝ → rootsOfUnity 2 ℝ) =
      S.piecewise (fun _ => realQuadraticNegOne ^ c) (fun _ => 1) := by
    funext p
    rcases p with ⟨g, h⟩
    rw [determinantTwist_apply, KTheory.realQuadraticHilbertSymbol_apply]
    change (if (g, h) ∈ S then realQuadraticNegOne else 1) ^ c = _
    by_cases hm : (g, h) ∈ S <;> simp [Set.piecewise, hm]
  rw [hfun]
  apply continuous_const.piecewise ?_ continuous_const
  simp [hS.frontier_eq]

variable (σ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) ℝ) (rootsOfUnity 2 ℝ))

/-- The real specialization of the twisted determinant pullback, using the quadratic symbol. -/
noncomputable def realKPCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear r ℝ) (rootsOfUnity 2 ℝ) :=
  kpPullbackCocycle σ realQuadraticHilbertSymbol c

theorem realKPCocycle_apply_add_two (c : ℤ) (g h : GeneralLinear r ℝ) :
    realKPCocycle σ (c + 2) (g, h) = realKPCocycle σ c (g, h) := by
  let H := realQuadraticHilbertSymbol (GeneralLinear.determinant g) (GeneralLinear.determinant h)
  change σ (determinantEmbedding g, determinantEmbedding h) * H ^ ((c + 2) + 1) =
    σ (determinantEmbedding g, determinantEmbedding h) * H ^ (c + 1)
  have hH : H ^ 2 = 1 := Subtype.ext H.property
  rw [show c + 2 + 1 = c + 1 + 2 by omega, zpow_add, show H ^ (2 : ℤ) = 1 by exact hH, mul_one]

private theorem realQuadraticNegOne_ne_one : realQuadraticNegOne ≠ 1 := by
  intro h
  have hv := congrArg (fun a : rootsOfUnity 2 ℝ => ((a : ℝˣ) : ℝ)) h
  simp at hv
  norm_num at hv

private theorem lift_sq_at_involution (τ : CentralTwoCocycle (GeneralLinear r ℝ) (rootsOfUnity 2 ℝ))
    (x : τ.Extension) (hx : x.right * x.right = 1) : x * x = inl τ (τ (x.right, x.right)) := by
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left * x.left * τ (x.right, x.right) = τ (x.right, x.right)
    have h₂ : x.left ^ 2 = 1 := Subtype.ext x.left.property
    rw [← pow_two, h₂, one_mul]
  · exact hx

/-- Changing the real twist by one gives inequivalent extensions over the same base and coefficients. -/
theorem realKPCocycle_twist_step_inequivalent (hr : 0 < r) (c : ℤ)
    (f : (realKPCocycle σ c).Extension ≃* (realKPCocycle σ (c + 1)).Extension)
    (hbase : ∀ x, (f x).right = x.right)
    (hcoeff : ∀ a, f (inl (realKPCocycle σ c) a) = inl (realKPCocycle σ (c + 1)) a) : False := by
  let i : Fin r := ⟨0, hr⟩
  let t : Fin r → ℝˣ := Pi.mulSingle i (-1)
  let g := diagonalUnits t
  have ht : t * t = 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [t, ← pow_two]
    · simp [t, Pi.mulSingle_eq_of_ne h]
  have hg : g * g = 1 := by
    change diagonalUnits t * diagonalUnits t = 1
    rw [← map_mul, ht, map_one]
  have hdet : GeneralLinear.determinant g = -1 := by
    change GeneralLinear.determinant (diagonalUnits t) = -1
    rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  have hH : realQuadraticHilbertSymbol (GeneralLinear.determinant g) (GeneralLinear.determinant g) =
      realQuadraticNegOne := by
    rw [hdet, KTheory.realQuadraticHilbertSymbol_apply]
    simp
  let τ := realKPCocycle σ c
  let τ' := realKPCocycle σ (c + 1)
  have htwist : τ' (g, g) = τ (g, g) * realQuadraticNegOne := by
    change σ (determinantEmbedding g, determinantEmbedding g) *
        (realQuadraticHilbertSymbol (GeneralLinear.determinant g) (GeneralLinear.determinant g)) ^ ((c + 1) + 1) =
      (σ (determinantEmbedding g, determinantEmbedding g) *
        (realQuadraticHilbertSymbol (GeneralLinear.determinant g) (GeneralLinear.determinant g)) ^ (c + 1)) *
        realQuadraticNegOne
    rw [hH, zpow_add, zpow_one, mul_assoc]
  let x := sectionMap τ g
  have hx : x * x = inl τ (τ (g, g)) := lift_sq_at_involution τ x hg
  have hfx : (f x).right = g := hbase x
  have hf : f x * f x = inl τ' (τ' (g, g)) := by
    have he := lift_sq_at_involution τ' (f x) (by rw [hfx]; exact hg)
    rwa [hfx] at he
  have he : inl τ' (τ' (g, g)) = inl τ' (τ (g, g)) := by
    rw [← hf, ← map_mul, hx, hcoeff]
  have hz := inl_injective τ' he
  rw [htwist] at hz
  exact realQuadraticNegOne_ne_one (mul_left_cancel (hz.trans (mul_one _).symm))

end Langlands.KazhdanPatterson
