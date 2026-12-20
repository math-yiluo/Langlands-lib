import Langlands.Endoscopy.ArthurGamma
import Mathlib.RepresentationTheory.Intertwining

/-! The diagonal transition in the proof of AGIKMS Proposition 4.5.2. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter Topology LocalFactor
universe g u v w

namespace MixedTransition
variable {G : Type g} [Group G] {U : Type u} [AddCommGroup U] [Module ℂ U]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The sequence on the Aubert side. The diagonal submodule has no equivariant retraction. -/
structure Extension (δ : Representation ℂ G U) (I : Representation ℂ G V)
    (π : Representation ℂ G W) where
  j : δ.IntertwiningMap I
  q : I.IntertwiningMap π
  inj : Function.Injective j
  surj : Function.Surjective q
  exactness : j.toLinearMap.range = q.toLinearMap.ker
  nonsplit : ¬ ∃ p : I.IntertwiningMap δ, ∀ x, p (j x) = x

/-- Weak holomorphy in a common model for the induced family. -/
def Regular (R : ℂ → Module.End ℂ V) : Prop :=
  ∀ v (ℓ : Module.Dual ℂ V), AnalyticAt ℂ (fun z => ℓ (R z v)) 0

variable {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- The signed dual action and the normalized intertwiners on the middle term and
on the diagonal submodule. The scalar factors restore the unnormalized operators. -/
structure Comparison (E : Extension δ I π) (θ : G ≃* G) (r β : ℂ) (a b : ℂ → ℂ) where
  S : U ≃ₗ[ℂ] U
  A : W ≃ₗ[ℂ] W
  signed : Module.End ℂ V
  twists : ∀ g x, signed (I g x) = I (θ g) (signed x)
  twistsSub : ∀ g x, S (δ g x) = δ (θ g) (S x)
  sub : ∀ x, signed (E.j x) = r • E.j (S x)
  quot : ∀ x, E.q (signed x) = β • A (E.q x)
  middle : ℂ → Module.End ℂ V
  diagonal : ℂ → Module.End ℂ U
  reg : Regular middle
  regSub : Regular diagonal
  normalized : ∀ g x, middle 0 (I g x) = I (θ g) (middle 0 x)
  onQuot : ∀ x, E.q (middle 0 x) = A (E.q x)
  onDiag : diagonal 0 = S.toLinearMap
  natural : ∀ x, ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z • middle z (E.j x) = b z • E.j (diagonal z x)
end MixedTransition

/-- The quotient of normalizing factors extends holomorphically with value
`r / β`, the ratio of the two scalars of the signed dual action. -/
def MixedTransitionStatement : Prop :=
  ∀ {G : Type g} [Group G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
    (E : MixedTransition.Extension δ I π) (θ : G ≃* G) (r β : ℂ) (a b : ℂ → ℂ)
    (T : MixedTransition.Comparison E θ r β a b),
    β ≠ 0 → (∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0) →
    ExtendsAtZero (fun z => b z / a z) (r / β) ∧
      ∀ x, T.middle 0 (E.j x) = (r / β) • E.j (T.S x)

end Langlands.Endoscopy.CoTempered
