import Langlands.Endoscopy.CoTempered.DiagramSpecialization
import Mathlib.Analysis.Meromorphic.Order

/-! # The unpaired rectangle on the line of standard exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r w

/-- Before cutting the image of the long map out of either column. -/
structure Rectangle (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] where
  P₂ : Inducing.{g,r} G
  P₁ : Inducing.{g,r} G
  P₀ : Inducing.{g,r} G
  wP₂ : Inducing.{g,r} G
  wP₁ : Inducing.{g,r} G
  wP₀ : Inducing.{g,r} G
  reorder : P₂.act.IntertwiningMap P₁.act
  long : P₁.act.IntertwiningMap P₀.act
  bottom : P₀.act.IntertwiningMap wP₀.act
  sorted : P₂.act.IntertwiningMap wP₂.act
  reorder' : wP₂.act.IntertwiningMap wP₁.act
  long' : wP₁.act.IntertwiningMap wP₀.act

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Retain all six arrows, forgetting the intermediate maximal inductions. -/
def Fiber.rectangle (F : Fiber.{g,r} G) (B : F.Bottom) : Rectangle.{g,r} G :=
  ⟨F.P₂, F.left.P₁, F.left.P₀, F.wP₂, F.right.P₁, F.right.P₀,
   F.left.reorder, F.left.long, B, F.sorted, F.right.reorder, F.right.long⟩

/-- The graph of a partial family of normalized operators. At any fixed source,
target and Weyl element, its value is unique. -/
structure Multiplicative (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (W : Type w) [Group W] where
  graph : ∀ {A B : Inducing.{g,r} G}, W → A.act.IntertwiningMap B.act → Prop
  unique : ∀ {A B : Inducing.{g,r} G} {u : W} {f h : A.act.IntertwiningMap B.act},
    graph u f → graph u h → f = h
  comp : ∀ {A B C : Inducing.{g,r} G} {u v : W}
    {f : A.act.IntertwiningMap B.act} {h : B.act.IntertwiningMap C.act},
    graph u f → graph v h → graph (v * u) (h.comp f)

namespace Rectangle
variable (A : Rectangle.{g,r} G)

/-- Membership in a multiplicative system at tempered data. -/
def TemperedValues {W : Type w} [Group W] (w₁ w₂ u : W) : Prop :=
  ∃ T : Multiplicative.{g,r,w} G W,
    T.graph w₂ A.reorder ∧ T.graph w₁ A.long ∧ T.graph u A.bottom ∧
    T.graph (w₂⁻¹ * u * w₂) A.sorted ∧ T.graph w₂ A.reorder' ∧ T.graph w₁ A.long'

abbrev leftPath := A.bottom.comp (A.long.comp A.reorder)
abbrev rightPath := A.long'.comp (A.reorder'.comp A.sorted)

/-- Coefficient continuation along an auxiliary line. The target of the
specialization is the parameter `1` on this line. -/
def Continues (Y : ℂ → Rectangle.{g,r} G) : Prop :=
  ∃ (input : ∀ z, (Y 1).P₂.Sec ≃ₗ[ℂ] (Y z).P₂.Sec)
    (output : ∀ z, (Y z).wP₀.Sec ≃ₗ[ℂ] (Y 1).wP₀.Sec),
    ∀ (f : (Y 1).P₂.Sec) (l : Module.Dual ℂ (Y 1).wP₀.Sec),
      let a := fun z => l (output z ((Y z).leftPath (input z f)))
      let b := fun z => l (output z ((Y z).rightPath (input z f)))
      MeromorphicOn a Set.univ ∧ MeromorphicOn b Set.univ ∧ ContinuousAt a 1 ∧ ContinuousAt b 1

end Rectangle

/-- Descending exponents for the GL block followed by the fixed residual exponents. -/
def exponents (b : ℕ+) {k : ℕ} (e : Fin k → ℝ) (s : ℂ) : Sum (Fin b.val) (Fin k) → ℂ :=
  Sum.elim (fun i => s + ((b.val : ℂ) - 1) / 2 - (i.val : ℂ)) (fun j => (e j : ℂ))

/-- On the imaginary axis every coordinate is purely imaginary. At `1` the
parameter is `p`. -/
def through {ι : Type*} (p : ι → ℂ) (z : ℂ) (i : ι) : ℂ :=
  (p i).im * Complex.I + z * (p i).re

/-- Two multiplications in each order, continued from imaginary exponents. -/
def UpperRectangleStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Type w} [Group W] (w₁ w₂ u : W) (b : ℕ+) {k : ℕ} (e : Fin k → ℝ)
    (X : (Sum (Fin b.val) (Fin k) → ℂ) → Rectangle.{g,r} G)
    (F : ℂ → Fiber.{g,r} G) (B : ∀ s, (F s).Bottom),
    Commute u w₁ →
    (∀ p, (∀ i, (p i).re = 0) → (X p).TemperedValues w₁ w₂ u) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), Rectangle.Continues (fun z => X (through (exponents b e s) z))) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), X (exponents b e s) = (F s).rectangle (B s)) →
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).Upper (B s)

end Langlands.Endoscopy.CoTempered.MainDiagram
