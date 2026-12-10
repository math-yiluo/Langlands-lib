import Langlands.Shimura.PEL.HarrisNormOneNegativeCartanCover
import Langlands.Shimura.PEL.HarrisNormOneUniformCartanBounds

/-! # The translated rank-two Cartan bound at nonnegative split parameter -/

noncomputable section

open Algebra Matrix MeasureTheory NumberField Set
open Langlands.Analysis
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)
  {m : ℕ} (eSplit : Fin (m + 1) ≃ J × Fin 2)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin 2) (Fin 2) ℂ)
local notation "d" => C.distinguished
local notation "s" => harrisNormOneWittCoordinates 0 d
local notation "X" => harrisNormOneSplitGenerator D C re eSplit
local notation "exp₁" => harrisNormOneMatrixExponential D C
local notation "z" => fun _ : I => harrisRankTwoWittSigns

/-- Over one real place in rank two, the weighted character on the translated
split Cartan with Witt signs `(1, -1)` is polynomially bounded for `t ≥ 0`.
The angular coordinates range over the bounded box `(-2π, 2π)`. -/
def HarrisNormOneRankTwoTranslatedCartanBoundStatement : Prop :=
  (∀ v : I, v = d) → eSplit 0 = (re d, 0) →
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ b : G₁, (normOneConjugatedMatrixRealization D C s b = fun v => Matrix.diagonal (z v)) →
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : Fin m → ℝ,
      (∀ i, |x i| < 2 * Real.pi) →
      let y := b * exp₁ (X (Fin.cons t x))
      IsRegularSemisimple D C y.val →
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C y.val) * ‖Θ y.val‖ ≤ B * (1 + t) ^ N

theorem harrisNormOneRankTwoTranslatedCartanBound :
    HarrisNormOneRankTwoTranslatedCartanBoundStatement.{u,v,w,h} D C re eSplit := by
  intro hplace he χ μ hμ P Θ hP hχ hΘ b hb
  have hnorm (v : I) (i : Fin 2) : ‖z v i‖ = 1 := by
    by_cases hi : i = 0 <;> simp [harrisRankTwoWittSigns, hi]
  have hsame (v : I) (i j : Fin 2)
      (hij : rankOneVandermondeWeights 0 d v i = rankOneVandermondeWeights 0 d v j) :
      z v i = z v j := by
    rw [hplace v] at hij
    have hl : Fin.last 1 = (1 : Fin 2) := rfl
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [rankOneVandermondeWeights, hl] at hij
  obtain ⟨B, N, hB, hpositive⟩ := harrisNormOneUniformSplitBound D C re eSplit
    χ μ hμ P Θ hP hχ hΘ he b z hb hnorm hsame
  let angles : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun x := Fin.cons 0 x
      map_add' x y := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> simp
      map_smul' t x := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> simp }
  let Y := LinearMap.comp X angles
  let phase (x : Fin m → ℝ) (v : I) (i : Fin 2) := harrisNormOneSplitAngles D C re eSplit x v i
  let eig (x : Fin m → ℝ) (v : I) (i : Fin 2) := z v i * Complex.exp ((phase x v i : ℂ) * Complex.I)
  have hdiag (x : Fin m → ℝ) :
      normOneConjugatedMatrixRealization D C s (b * exp₁ (Y x)) = fun v => Matrix.diagonal (eig x v) :=
    (harrisNormOneConcreteSplitCartan D C re eSplit he b z hb).2 x
  have hreg (x : Fin m → ℝ) : IsRegularSemisimple D C (b * exp₁ (Y x)).val := by
    apply (isRegularSemisimple_iff_injective_normOneDiagonal D C _ s _ (hdiag x)).2
    intro v
    rw [hplace v]
    have hp : phase x d 0 = phase x d 1 := by
      have hl : Fin.last 1 = (1 : Fin 2) := rfl
      simp [phase, harrisNormOneSplitAngles, harrisSplitCartanPhases_apply, hl]
    have hne : eig x d 0 ≠ eig x d 1 := by
      intro hEq
      have hbad : (1 : ℂ) = -1 := mul_right_cancel₀ (Complex.exp_ne_zero _) (by
        simpa [eig, hp, harrisRankTwoWittSigns, show (1 : Fin 2) ≠ 0 by decide] using hEq)
      norm_num at hbad
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  let K : Set (Fin m → ℝ) := Set.pi univ (fun _ => Icc (-(2 * Real.pi)) (2 * Real.pi))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B₀, hB₀, hzero⟩ := harrisNormOneEllipticChamberBound D C χ μ hμ P Θ hP hχ hΘ m Y b s eig
    (fun x y => harrisNormOneSplitGenerator_commute D C re eSplit (angles x) (angles y))
    (fun x => harrisNormOneSplitGenerator_commute_translate D C re eSplit b z hb (angles x))
    hdiag univ K isOpen_univ isPreconnected_univ univ_nonempty hK (fun x _ => hreg x)
  refine ⟨B + B₀, N, add_nonneg hB hB₀, fun t ht x hx hr => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · have hxK : x ∈ K := fun i _ => abs_le.mp (hx i).le
    simpa [Y, angles] using (hzero x ⟨mem_univ _, hxK⟩).trans (le_add_of_nonneg_left hB)
  · exact (hpositive t ht x hx hr).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₀) (by positivity))

end Langlands.Shimura.KottwitzReal
