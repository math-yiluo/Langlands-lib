import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerIndex

/-! # Transfer factors over lifts of an elliptic centralizer parameter -/

noncomputable section
open Langlands.Stabilization.Local.Weighted.Expansions
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Fixed centre diagrams and transfer factors in the split-component
equality case of descent. `res` is the map of component groups in
Mœglin–Waldspurger III.8.3(6). Lifts of elements of its kernel need not
be chosen compatibly with multiplication. -/
structure GermLiftWeights {S B Y : Type} (i : S → ℂ) (w : B → ℂ) (levi : Set Y) where
  p : S → B
  onto : Function.Surjective p
  D : S → CentralizerSquare.{0}
  fibre : ∀ s, (D s).project.ker ≃ {t // p t = p s}
  upper : ∀ s, i s = (D s).i
  lower : ∀ s, (D s).lowerWeight = w (p s)
  d : S → ℂ
  factor : S → Y → ℂ
  normalized : ∀ s y, y ∈ levi → d s * factor s y = 1
  C : Type
  N : Type
  [gc : CommGroup C]
  [gn : CommGroup N]
  [fn : Finite N]
  res : C →* N
  τ : Y → C →* ℂˣ
  restricts : ∀ y (χ : N →* ℂˣ), χ.comp res = τ y → y ∈ levi
  lift : ∀ s, C → (D s).project.ker → Prop
  covers : ∀ s x, x ∈ res.ker → ∃ z, lift s x z
  translate : ∀ s y, y ∉ levi → ∀ x z, lift s x z → ∀ u,
    let t := fun a => (fibre s a).val
    d (t (z * u)) * factor (t (z * u)) y =
      (τ y x : ℂ) * (d (t u) * factor (t u) y)

attribute [instance] GermLiftWeights.gc GermLiftWeights.gn GermLiftWeights.fn

namespace GermLiftWeights

variable {S B Y : Type} {i : S → ℂ} {w : B → ℂ} {levi : Set Y}
    (W : GermLiftWeights i w levi)

/-- Contribution before summing over the lifts of a barred parameter. -/
def term (s : S) (y : Y) : ℂ :=
  i s * (W.D s).e * (W.D s).c⁻¹ * (W.d s * W.factor s y)

end GermLiftWeights

/-- The transfer sum selects the Levi representatives. Its surviving
coefficients are exactly the barred endoscopic weights. -/
def GermLiftWeightsStatement : Prop :=
  ∀ {S B Y : Type} [Fintype S] [Fintype B] [Fintype Y]
    {i : S → ℂ} {w : B → ℂ} {levi : Set Y} (W : GermLiftWeights i w levi),
    (∀ b y, ∑ s : {s // W.p s = b}, W.term s.val y = if y ∈ levi then w b else 0) ∧
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (f : B → Y → V),
      ∑ s, ∑ y, W.term s y • f (W.p s) y =
        ∑ y with y ∈ levi, ∑ b, w b • f b y

end Langlands.Stabilization.Ordinary.Local
