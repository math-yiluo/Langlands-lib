import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialConjugacy
import Mathlib.FieldTheory.Separable

/-! # Ordinary descent for separable representatives in exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula Tempered MulAction NormedSpace Filter BaseChange QuotientIntegration
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe h f x a b r

/-- A single smaller chart works for every normalized system of separable
representatives. The scaled identity still uses tests from the original chart. -/
def OrdinaryExponentialStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X] [ContinuousSMul H X]
    [SMulCommClass H F X] (σ : A → A) (i : X → A) (ρ : H →* Aˣ)
    (e : OpenPartialHomeomorph X H),
    Continuous σ → σ 1 = 1 → Function.Involutive σ → (∀ a b, σ (a * b) = σ b * σ a) →
    (∀ᶠ g in 𝓝 (1 : Aˣ), σ g.val = (g⁻¹).val → g ∈ Set.range ρ) →
    Function.Injective ρ → Function.Injective i → Continuous i → i 0 = 0 →
    (∀ v, σ (i v) = -i v) → (∀ j v, i (j • v) = (ρ j).val * i v * ((ρ j)⁻¹).val) →
    0 ∈ e.source → (∀ᶠ v in 𝓝 (0 : X), (ρ (e v)).val = exp (i v)) →
    ∃ f : OpenPartialHomeomorph X H,
      0 ∈ f.source ∧ 1 ∈ f.target ∧ f.source ⊆ e.source ∧ (∀ v ∈ f.source, f v = e v) ∧
      ConjugacyChart f ∧
      ∀ {I : Type b} (T : TwistedTransferDatum.{h,b,r} H (MonoidHom.id H) I) (d : ℕ),
        T.IsNormalized ν → (∀ γ j, IsSeparable F (ρ (T.rep γ j)).val) →
        ∃ R : Fˣ → I → OrbitRow ν X,
          (∀ t γ, let B := R t γ
            ∃ (idx : Fin B.count ↪ T.Rep γ) (c : B.Classes),
              (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ f.source,
                IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ j) (e v)) ∧
              (∀ k, let y := T.rep γ (idx k)
                let v := t ^ 2 • (B.term k).x
                v ∈ f.source ∧ (c k).γ = e v ∧ (c k).InChartAt f d t ∧
                (c k).weight = T.factor γ y ∧
                (∀ x, t ^ 2 • x ∈ f.source → (x ∈ orbit H (B.term k).x ↔
                  IsTwistedConjugate ⊤ (MonoidHom.id H) y (e (t ^ 2 • x)))) ∧
                ∀ b : SchwartzBruhat H, (c k).integral b = orbitalIntegral y (T.quotientMeasure y) b) ∧
              ∀ b : SchwartzBruhat H, Function.support b ⊆ f.target →
                ordinarySum T γ b = B.groupValue c b) ∧
          ∀ rank, Module.finrank F X = d + rank → ∀ (t : ℕ → Fˣ)
            (M : ℕ → SchwartzBruhat X → SchwartzBruhat H)
            (π : Module.End ℂ (SchwartzBruhat H)) (SO : I → Distribution H),
            Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
            (∀ φ, ∀ᶠ n in atTop, InChart e (regularDilation d (t n) φ) (M n φ)) →
            (∀ γ (b : SchwartzBruhat H), Function.support b ⊆ f.target → SO γ (π b) = ordinarySum T γ b) →
            ∀ φ, ∀ᶠ n in atTop, ∀ γ, SO γ (π (M n φ)) =
              ((dilationRadius (t n) ^ 2) ^ rank)⁻¹ * (R (t n) γ).value φ

end Langlands.Endoscopy.Generic
