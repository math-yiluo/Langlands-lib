import Langlands.Shimura.PEL.HarrisNormOneDiagonalConjugationCoordinates
import Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice

/-! # Conjugation coordinates in a diagonal Harris Cartan basis -/

noncomputable section

open NumberField Algebra NormedSpace Matrix
open scoped Classical Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "ρ" => normOneMatrixRealization D C
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneMatrixEquiv D C
local notation "h𝔧" => normOneMatrixExp D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

private def matrixEntries : M ≃ₗ[ℂ] (I × Fin n × Fin n → ℂ) where
  toFun X j := X j.1 j.2.1 j.2.2
  invFun x v := Matrix.of fun i j => x (v, i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem diagonal_realization_inv (s : Mˣ) (b : G₁) (z : I → Fin n → ℂ)
    (hb : δ s b = fun v => diagonal (z v)) :
    (∀ v i, z v i ≠ 0) ∧ δ s b⁻¹ = fun v => diagonal (fun i => (z v i)⁻¹) := by
  have h : δ s b * δ s b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [hb] at h
  have he (v : I) (i j : Fin n) : z v i * (δ s b⁻¹) v i j = (1 : M) v i j := by
    simpa only [Pi.mul_apply, diagonal_mul] using congrArg (fun X : M => X v i j) h
  have hn (v : I) (i : Fin n) : z v i ≠ 0 := by
    intro hz
    simpa [hz] using he v i i
  refine ⟨hn, ?_⟩
  funext v
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ (hn v i)
  rw [he]
  by_cases hij : i = j
  · subst j
    simp [hn]
  · simp [hij]

private theorem exp_weight_difference (p q : ℤ) (t : ℝ) :
    (Real.exp ((p : ℝ) * t) : ℂ) * (Real.exp ((q : ℝ) * t) : ℂ)⁻¹ =
      (Real.exp (((p - q : ℤ) : ℝ) * t) : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_mul_inv,
    ← Real.exp_sub, Int.cast_sub, sub_mul]

/-- In a simultaneous diagonal matrix basis, the differences of the split
weights give the adjoint exponents for conjugation coordinates. -/
def HarrisNormOneMatrixCartanConjugationStatement : Prop :=
  ∀ (a : ℝ → G₁) (g : G₁) (s : Mˣ) (k : I → Fin n → ℤ) (z : I → Fin n → ℂ),
    (∀ t, δ s (a t) = fun v => diagonal (fun i => (Real.exp ((k v i : ℝ) * t) : ℂ))) →
    (δ s g = fun v => diagonal (z v)) →
    ∃ (L : 𝔧 →L[ℝ] 𝔧) (i : OpenPartialHomeomorph (ℝ × 𝔧) (ℝ × G₁)),
      (∀ X, Commute (ρ (a 1 * g)) (L X : M)) ∧
      (0 : ℝ × 𝔧) ∈ i.source ∧ (0, g) ∈ i.target ∧
      ∀ p ∈ i.source, (i p).1 = p.1 ∧ ∀ t, p.1 = Real.exp (-t) →
        IsConj (a t * (g * (e).symm ((h𝔧).expG (L p.2)))) (a t * (i p).2)

theorem harrisNormOneMatrixCartanConjugation :
    HarrisNormOneMatrixCartanConjugationStatement D C := by
  intro a g s k z ha hg
  let S : M ≃ₐ[ℂ] M := MulSemiringAction.toAlgEquiv ℂ M (ConjAct.toConjAct s)
  let B := (S.toLinearEquiv.trans matrixEntries).restrictScalars ℝ
  let K (j : I × Fin n × Fin n) : ℤ := k j.1 j.2.1 - k j.1 j.2.2
  let c (j : I × Fin n × Fin n) : ℂ := (z j.1 j.2.1)⁻¹ * z j.1 j.2.2
  obtain ⟨hz, hgi⟩ := diagonal_realization_inv D C s g z hg
  have hai (t : ℝ) : δ s (a t)⁻¹ =
      fun v => diagonal (fun i => (Real.exp ((k v i : ℝ) * t) : ℂ)⁻¹) :=
    (diagonal_realization_inv D C s (a t) _ (ha t)).2
  have hc (j) : c j ≠ 0 := mul_ne_zero (inv_ne_zero (hz _ _)) (hz _ _)
  have hBa (t : ℝ) (X : M) (j : I × Fin n × Fin n) :
      B (ρ (a t) * X * ρ (a t)⁻¹) j = (Real.exp ((K j : ℝ) * t) : ℂ) * B X j := by
    rcases j with ⟨v, i, j⟩
    change (S (ρ (a t) * X * ρ (a t)⁻¹)) v i j =
      (Real.exp (((k v i - k v j : ℤ) : ℝ) * t) : ℂ) * S X v i j
    rw [map_mul, map_mul, show S (ρ (a t)) = δ s (a t) from rfl,
      show S (ρ (a t)⁻¹) = δ s (a t)⁻¹ from rfl, ha, hai]
    simp only [Pi.mul_apply, mul_diagonal, diagonal_mul]
    rw [← exp_weight_difference]
    ring
  have hBg (X : M) (j : I × Fin n × Fin n) :
      B (ρ g⁻¹ * X * ρ g) j = c j * B X j := by
    rcases j with ⟨v, i, j⟩
    change (S (ρ g⁻¹ * X * ρ g)) v i j = ((z v i)⁻¹ * z v j) * S X v i j
    rw [map_mul, map_mul, show S (ρ g⁻¹) = δ s g⁻¹ from rfl,
      show S (ρ g) = δ s g from rfl, hgi, hg]
    simp only [Pi.mul_apply, mul_diagonal, diagonal_mul]
    ring
  obtain ⟨L, i, hLg, hLa, hi₀, hig, hi⟩ :=
    harrisNormOneDiagonalConjugationCoordinates D C a g B K c hc hBa hBg
  refine ⟨L, i, fun X => ?_, hi₀, hig, hi⟩
  have hA : Commute (ρ (a 1)) (L X : M) := by
    have h := congrArg (fun Y : M => Y * ρ (a 1)) (hLa 1 X)
    change (ρ (a 1) * (L X : M) * ρ (a 1)⁻¹) * ρ (a 1) = (L X : M) * ρ (a 1) at h
    rwa [mul_assoc (ρ (a 1) * (L X : M)), ← map_mul, inv_mul_cancel, map_one, mul_one] at h
  have hG : Commute (ρ g) (L X : M) := by
    have h := congrArg (fun Y : M => ρ g * Y) (hLg X)
    change ρ g * (ρ g⁻¹ * (L X : M) * ρ g) = ρ g * (L X : M) at h
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h
    exact h.symm
  rw [map_mul]
  exact hA.mul_left hG

end Langlands.Shimura.KottwitzReal
