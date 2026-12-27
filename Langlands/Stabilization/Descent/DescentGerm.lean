import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Group.Units

/-! # Normalization and changes of arguments in MW VII.5.7 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Filter _root_.Topology

universe u

/-- The two factors evaluated at a regular matching tuple approaching
zero. The continuous linear functional is zero in the finite case. -/
structure DescentGerm where
  X : Type u
  l : Filter X
  nontrivial : l.NeBot
  E : Type u
  [add : AddCommGroup E]
  [moduleE : Module ℝ E]
  [top : TopologicalSpace E]
  Y : X → E
  b : E →L[ℝ] ℂ
  small : Tendsto Y l (𝓝 0)
  twisted : X → ℂˣ
  descended : X → ℂˣ

attribute [instance] DescentGerm.add DescentGerm.moduleE DescentGerm.top

namespace DescentGerm

variable (D : DescentGerm.{u})

/-- The local comparison supplied by (i) or (ii), on matching arguments. -/
def Law (δ : ℂˣ) : Prop :=
  ∀ᶠ x in D.l, (D.twisted x : ℂ) = (δ : ℂ) * D.descended x * Complex.exp (D.b (D.Y x))

/-- Two choices evaluated on a common family of matching tuples. -/
def Change (D' : DescentGerm.{u}) (t s : ℂˣ) : Prop :=
  ∃ (Z : Type u) (l : Filter Z) (_ : l.NeBot) (x : Z → D.X) (x' : Z → D'.X),
    Tendsto x l D.l ∧ Tendsto x' l D'.l ∧
    ∀ᶠ z in l, D'.twisted (x' z) = t * D.twisted (x z) ∧
      D'.descended (x' z) = s * D.descended (x z)

end DescentGerm

/-- Recover the constant by a regular limit, compute the hyperspecial
normalization, and track both changes of factors over the selected places. -/
def DescentGermStatement : Prop :=
  (∀ (D : DescentGerm.{u}) (δ : ℂˣ), D.Law δ →
    Tendsto (fun x => (D.twisted x : ℂ) / D.descended x) D.l (𝓝 (δ : ℂ)) ∧
    (∀ δ', D.Law δ' → δ' = δ) ∧
    ((∀ᶠ x in D.l, D.b (D.Y x) = 0) → ∀ᶠ x in D.l, D.twisted x = δ * D.descended x) ∧
    ∀ (G : Type u) [Group G] (ω : G →* ℂˣ) (h : G) (replaced : D.X → ℂˣ),
      (∀ᶠ x in D.l, replaced x = ω h * D.twisted x) →
      (∀ᶠ x in D.l, replaced x = D.descended x) → δ = (ω h)⁻¹) ∧
  (∀ (D D' : DescentGerm.{u}) (δ δ' t s : ℂˣ), D.Law δ → D'.Law δ' → D.Change D' t s →
    δ' * s = t * δ) ∧
  ∀ {ι : Type u} (V : Finset ι) (D D' : ι → DescentGerm.{u}) (δ δ' t s : ι → ℂˣ),
    (∀ i ∈ V, (D i).Law (δ i) ∧ (D' i).Law (δ' i) ∧ (D i).Change (D' i) (t i) (s i)) →
    (∏ i ∈ V, δ' i) * (∏ i ∈ V, s i) = (∏ i ∈ V, t i) * (∏ i ∈ V, δ i)

end Langlands.Stabilization.Descent
