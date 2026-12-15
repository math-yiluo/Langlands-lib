import Langlands.Endoscopy.Parameter.TemperedProduct

/-! # Changing one summand to its Deligne diagonal in the pairwise product -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Filter _root_.Topology LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {t : ℕ}

private theorem prod_incident {M : Type*} [CommMonoid M] (k : Fin t) (g : Fin t → M) :
    (∏ i, ∏ j ∈ Finset.Ioi i,
      (if j = k then g i else 1) * (if i = k then g j else 1)) =
      ∏ i ∈ Finset.univ.erase k, g i := by
  have h (i : Fin t) : (∏ j ∈ Finset.Ioi i, if i = k then g j else 1) =
      if i = k then ∏ j ∈ Finset.Ioi i, g j else 1 := by
    by_cases hi : i = k <;> simp [hi]
  simp only [Finset.prod_mul_distrib, h, Finset.prod_ite_eq', Finset.mem_Ioi,
    Finset.mem_univ, ite_true]
  have he : Finset.Ioi k = Finset.univ.filter (fun i => k < i) := by ext; simp
  have he' : Finset.univ.erase k = Finset.univ.filter (fun i => i ≠ k) := by ext; simp
  rw [he, he', Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases lt_trichotomy i k with hi|hi|hi
  · simp [hi, hi.not_gt, hi.ne]
  · simp [hi]
  · simp [hi, hi.not_gt, hi.ne']

variable {W : Type u} [Group W] [TopologicalSpace W] {d : Fin t → ℕ}

/-- Keep the index set and change just the indicated summand to its Deligne diagonal. -/
def diagonalAt (X : ∀ i, ARep nonarchimedean W (d i)) (k i : Fin t) :
    ARep nonarchimedean W (d i) := if i = k then diagonalD (X i) else X i

theorem diagonalAt_tempered (X : ∀ i, ARep nonarchimedean W (d i)) (k : Fin t) :
    TemperedA (diagonalAt X k k) := by
  simpa [diagonalAt] using diagonalD_tempered (X k)

theorem diagonalAt_diagonalWeil (X : ∀ i, ARep nonarchimedean W (d i)) (k i : Fin t)
    [IsTopologicalGroup W] (ν : WeilNorm W) : diagonalWeil (diagonalAt X k i) ν = diagonalWeil (X i) ν := by
  unfold diagonalAt
  split <;> rfl

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
  (s : QuadraticWeilLift F E) (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)
  (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- The gamma quotient comparing the old and new denominators. -/
def transitionRatio (z : ℂ) : ℂ :=
  normalizedGamma.{u,v} F E (s.pairDenominator A B) ψ μ z /
    normalizedGamma.{u,v} F E (s.pairDenominator A (diagonalD B)) ψ μ z

theorem pairRatio_diagonalD (z : ℂ) : s.pairRatio.{u,v} A (diagonalD B) ψ μ =ᶠ[𝓝[≠] z]
    fun w => s.pairRatio.{u,v} A B ψ μ w * s.transitionRatio.{u,v} A B ψ μ w := by
  filter_upwards [normalizedGamma_eventually_ne_zero.{u,v} (s.pairDenominator A B) ψ μ z]
    with w hw
  unfold pairRatio transitionRatio
  rw [div_mul_div_cancel₀ hw]
  rfl

/-- Cross terms for the chosen summand, with its conjugate in the second slot. -/
def transitionProduct (k : Fin t) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.univ.erase k, s.transitionRatio.{u,v} (X i) (X k) ψ μ z

theorem pairProduct_diagonalAt (k : Fin t) (z : ℂ) :
    s.pairProduct.{u,v} (diagonalAt X k) ψ μ =ᶠ[𝓝[≠] z]
      fun w => s.pairProduct.{u,v} X ψ μ w * s.transitionProduct.{u,v} X ψ μ k w := by
  have hall : ∀ᶠ w in 𝓝[≠] z, ∀ i, s.pairRatio.{u,v} (X i) (diagonalD (X k)) ψ μ w =
      s.pairRatio.{u,v} (X i) (X k) ψ μ w * s.transitionRatio.{u,v} (X i) (X k) ψ μ w :=
    eventually_all.mpr fun i => s.pairRatio_diagonalD (X i) (X k) ψ μ z
  filter_upwards [hall] with w hw
  unfold pairProduct transitionProduct
  rw [← prod_incident, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hn := (Finset.mem_Ioi.mp hj).ne
  by_cases hi : i = k
  · subst i
    simp only [diagonalAt, ite_true, ite_eq_right hn.symm, one_mul]
    rw [s.pairRatio_comm (diagonalD _) _, hw, s.pairRatio_comm (X k) (X j)]
  · by_cases h : j = k
    · subst j
      simpa [diagonalAt, hi] using hw i
    · simp [diagonalAt, hi, h]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
