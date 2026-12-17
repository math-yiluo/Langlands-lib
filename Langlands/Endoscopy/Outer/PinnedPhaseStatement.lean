import Langlands.Endoscopy.Outer.PureTransferStatement

/-! # Split calibration for pinned twisted transfer -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open HarmonicAnalysis Filter
open scoped Topology

universe u v w

/-- Factors for related pairs only. The discriminant term is handled by
normalizing orbital integrals and their centralizer measures. -/
structure WhittakerFactors (Q G : Type w) where
  prime : Bool
  epsilon : ℂˣ
  splitting : Q → G → ℂˣ
  roots : Q → G → ℂˣ
  pairing : Q → G → ℂˣ

variable {Q G F : Type w} [Field F] [TopologicalSpace F]

/-- The two corrected Whittaker formulas with the fourth term removed. -/
def WhittakerFactors.weight (Δ : WhittakerFactors Q G) (t : Q) (δ : G) : ℂ :=
  let i := Δ.splitting t δ
  let ii := Δ.roots t δ
  let iii := Δ.pairing t δ
  ↑(if Δ.prime then Δ.epsilon * (i * iii)⁻¹ * ii else Δ.epsilon * i * ii⁻¹ * iii)

/-- Evaluate on the torus of the pinning. Both Galois representations in
the epsilon quotient are trivial. Use trivial restricted root characters.
The hypercohomology pairing restricts to a smooth torus character. -/
def WhittakerFactors.Pinned (Δ : WhittakerFactors Q G) (a b : ℕ)
    (t : ℕ → Q) (δ : ℕ → G) (z : ℕ → Fin (a + b) → Fˣ) : Prop :=
  Tendsto z atTop (𝓝 1) ∧
  (∃ e : ℕ → ℂˣ, Δ.epsilon = e (a + b) / (e a * e b) ∧
    ∀ i j, e (i + j) = e i * e j) ∧
  (∀ᶠ k in atTop, Δ.splitting (t k) (δ k) = 1) ∧
  (∃ (N : ℕ) (arg : ℕ → Fin N → Fˣ), ∀ᶠ k in atTop,
    Δ.roots (t k) (δ k) = ∏ j, (1 : Fˣ →* ℂˣ) (arg k j)) ∧
  ∃ χ : (Fin (a + b) → Fˣ) →* ℂˣ, (∀ᶠ x in 𝓝 1, χ x = χ 1) ∧
    ∀ᶠ k in atTop, Δ.pairing (t k) (δ k) = χ (z k)

variable {R : Type v} {X : Type u} [TopologicalSpace X]

/-- On the split ray, the normalized orbital integral is eventually the
sum of all regular nilpotent integrals, times the weight. -/
def Germs.SplitFormula (A : Germs R X) (ray : R → ℕ → R) (split : R)
    (weight : ℕ → ℂ) : Prop :=
  ∃ S : Finset (Fin A.nil.count), ∀ f, ∀ᶠ k in atTop,
    A.orbital (ray split k) f =
      weight k * (A.nil.regular f + ∑ j ∈ S, A.nil.other j f)

/-- Split calibration for both conventions, with no prescribed value for
the product of the transfer factors or the leading germs. -/
def PinnedPhaseStatement : Prop :=
  ∀ {Q G F : Type w} [Field F] [TopologicalSpace F] {R : Type v}
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Germs R X) (B : Germs R Y) (C : Germs R Z) (ray : R → ℕ → R) (split : R)
    (Δ : WhittakerFactors Q G) (a b : ℕ) (t : ℕ → Q) (δ : ℕ → G)
    (z : ℕ → Fin (a + b) → Fˣ),
    A.Laws ray → B.Laws ray → C.Laws ray →
    Δ.Pinned a b t δ z →
    A.SplitFormula ray split (fun k => Δ.weight (t k) (δ k)) →
    B.SplitFormula ray split (fun _ => 1) → C.SplitFormula ray split (fun _ => 1) →
    (∀ᶠ k in atTop, Δ.weight (t k) (δ k) = 1) ∧
      A.leading split = 1 ∧ B.leading split = 1 ∧ C.leading split = 1

end Langlands.Endoscopy.Outer
