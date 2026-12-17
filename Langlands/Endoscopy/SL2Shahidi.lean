import Langlands.Endoscopy.SL2Coefficient
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # Change of pinning for the split rank-one coefficient -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery Langlands.GroupScheme.SplitExistence
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

/-- The representative for the negative splitting. -/
def shahidiWeyl (K : Type u) [Field K] : G K := sl2Weyl⁻¹

theorem shahidi_chart {K : Type u} [Field K] (x : K) :
    (shahidiWeyl K)⁻¹ * sl2Upper x = sl2Diag (-1) * chart x := by
  rw [shahidiWeyl, inv_inv, chart, ← mul_assoc]
  congr 1
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Weyl, Fin.sum_univ_two]

/-- The unnormalized integral with Shahidi's representative. -/
def shahidiJ {K : Type u} [Field K] [TopologicalSpace K] [MeasurableSpace K]
    (μ : AdditiveHaarMeasure K) (f : G K → ℂ) (g : G K) : ℂ :=
  ∫ x, f ((shahidiWeyl K)⁻¹ * sl2Upper x * g) ∂μ.measure

/-- For the identity extension both induction of the trivial character and
pullback by the trace are identities. -/
def splitLambda {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) : ℂ :=
  letI := T.topology
  letI := borel F.Carrier
  centeredConstant T 1 ψ μ.measure / centeredConstant T 1 ψ μ.measure

/-- Both revised products specialize to the same coefficient for split SL₂. -/
def ShahidiStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : AdditiveHaarMeasure F.Carrier),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → IsSelfDual ψ μ →
    let ψ' := ψ.scale (-1)
    let γ' := tateGamma T χ ψ' μ
    let S₁ := fun s => (splitLambda T ψ' μ)⁻¹ * γ' s
    let S₂ := fun s => (splitLambda T ψ μ)⁻¹ * γ' s
    let J' := fun s f => (χ (-1) : ℂ) • continuedJ T χ μ s f
    (∀ t : F.Carrier, ψ'.complex (-t) = ψ.complex t) ∧ IsSelfDual ψ' μ ∧
    splitLambda T ψ μ = 1 ∧ splitLambda T ψ' μ = 1 ∧ S₁ = S₂ ∧
    (∀ s, S₁ s = (χ (-1) : ℂ) * tateGamma T χ ψ μ s) ∧
    (∀ s : ℂ, 0 < s.re → ∀ f, IsSection χ s f →
      shahidiJ μ f = (χ (-1) : ℂ) • intertwine μ f ∧ J' s f = shahidiJ μ f ∧
      (s.re < 1 → S₁ s * stableOmega ψ μ (shahidiJ μ f) = omega ψ μ f)) ∧
    MeromorphicOn S₁ Set.univ ∧
    (∀ f, IsFamily χ f → ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
      S₁ s * stableOmega ψ μ (J' s (f s)) = stableOmega ψ μ (f s)) ∧
    ∀ C : ℂ → ℂ, MeromorphicOn C Set.univ →
      (∀ f, IsFamily χ f → ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
        C s * stableOmega ψ μ (J' s (f s)) = stableOmega ψ μ (f s)) →
      ∀ z : ℂ, C =ᶠ[𝓝[≠] z] S₁

end Langlands.Endoscopy.SL2
