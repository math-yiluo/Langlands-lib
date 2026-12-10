import Langlands.Shimura.PEL.HarrisNormOneGlobalCartanParameters
import Langlands.Shimura.PEL.HarrisNormOneMatrixCartanConjugation
import Langlands.Shimura.PEL.HarrisNormOneMatrixCentralizerRank

/-! # Cartan parameter shifts in a norm-one conjugation chart -/

noncomputable section

open NumberField Algebra NormedSpace Matrix
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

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
local notation "exp₁" => harrisNormOneMatrixExponential D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

theorem harrisNormOneMatrixExponential_add_of_commute (X Y : 𝔧)
    (hXY : Commute (X : M) (Y : M)) :
    exp₁ (X + Y) = exp₁ X * exp₁ Y := by
  apply (isClosedEmbedding_normOneMatrixUnit D C).injective
  apply Units.ext
  change ρ (exp₁ (X + Y)) = ρ (exp₁ X * exp₁ Y)
  rw [map_mul, normOneMatrixRealization_exponential, normOneMatrixRealization_exponential,
    normOneMatrixRealization_exponential, Submodule.coe_add, exp_add_of_commute hXY]

/-- In the diagonal conjugation chart, the Lie displacement is a continuous
parameter shift whenever the Cartan parameters span the regular centralizer. -/
def HarrisNormOneCartanShiftStatement : Prop :=
  ∀ (m : ℕ) (X : (Fin m → ℝ) →ₗ[ℝ] 𝔧) (b : G₁) (x₀ : Fin m → ℝ),
    m = Fintype.card I * n → Function.Injective X →
    (∀ x y, Commute (X x : M) (X y : M)) →
    let τ (x : Fin m → ℝ) := b * exp₁ (X x)
    let g := τ x₀
    ∀ (a : ℝ → G₁) (s : Mˣ) (k : I → Fin n → ℤ) (z : I → Fin n → ℂ),
      (∀ t, δ s (a t) = fun v => diagonal (fun i => (Real.exp ((k v i : ℝ) * t) : ℂ))) →
      (δ s g = fun v => diagonal (z v)) →
      IsRegularSemisimple D C (a 1 * g).val →
      (∀ x, Commute (ρ (a 1 * g)) (X x : M)) →
      ∃ (y₀ : G₁) (W : Set (ℝ × G₁)) (u : ℝ × G₁ → (Fin m → ℝ)),
        IsOpen W ∧ (0, y₀) ∈ W ∧ ContinuousOn u W ∧ u (0, y₀) = 0 ∧
        ∀ p ∈ W, ∀ t, p.1 = Real.exp (-t) →
          IsConj (a t * τ (x₀ + u p)) (a t * p.2)

theorem harrisNormOneCartanShift : HarrisNormOneCartanShiftStatement D C := by
  intro m X b x₀ hm hX hcomm τ g a s k z ha hg hreg hcentral
  obtain ⟨B, hB⟩ := exists_harrisNormOneMatrixCartanLieEquiv D C (a 1 * g) hreg X hX
    (by rw [Module.finrank_fin_fun, hm]) hcentral
  obtain ⟨L, i, hL, hi₀, _, hi⟩ :=
    harrisNormOneMatrixCartanConjugation D C a g s k z ha hg
  let Z : Submodule ℝ 𝔧 := normOneMatrixCentralizerLie D C (a 1 * g)
  let L' : 𝔧 →ₗ[ℝ] Z := L.toLinearMap.codRestrict Z fun Y =>
    (mem_normOneMatrixCentralizerLie_iff D C (a 1 * g) (L Y)).mpr (hL Y)
  let Q : 𝔧 →L[ℝ] (Fin m → ℝ) :=
    (B.symm.toLinearMap.comp L').toContinuousLinearMap
  have hQ (Y : 𝔧) : X (Q Y) = L Y := by
    change X (B.symm (L' Y)) = L Y
    rw [← hB, B.apply_symm_apply]
    rfl
  let u (p : ℝ × G₁) := Q (i.symm p).2
  let y₀ := (i (0 : ℝ × 𝔧)).2
  have hcenter : i (0 : ℝ × 𝔧) = (0, y₀) :=
    Prod.ext (hi 0 hi₀).1 rfl
  have hmem : (0, y₀) ∈ i.target := hcenter ▸ i.map_source hi₀
  have hu₀ : u (0, y₀) = 0 := by
    rw [← hcenter]
    change Q (i.symm (i (0 : ℝ × 𝔧))).2 = 0
    rw [i.left_inv hi₀]
    exact map_zero Q
  refine ⟨y₀, i.target, u, i.open_target, hmem,
    Q.continuous.comp_continuousOn (continuous_snd.comp_continuousOn i.continuousOn_symm),
    hu₀, fun p hp t ht => ?_⟩
  have hi' := hi (i.symm p) (i.map_target hp)
  have hp₁ : (i.symm p).1 = p.1 := by
    rw [i.right_inv hp] at hi'
    exact hi'.1.symm
  have hconj := hi'.2 t (hp₁.trans ht)
  rw [i.right_inv hp] at hconj
  have hτ : τ (x₀ + u p) = g * exp₁ (L (i.symm p).2) := by
    change b * exp₁ (X (x₀ + u p)) = (b * exp₁ (X x₀)) * exp₁ (L (i.symm p).2)
    rw [map_add, harrisNormOneMatrixExponential_add_of_commute D C _ _ (hcomm x₀ (u p)),
      mul_assoc, show X (u p) = L (i.symm p).2 from hQ _]
  rw [hτ]
  exact hconj

end Langlands.Shimura.KottwitzReal
