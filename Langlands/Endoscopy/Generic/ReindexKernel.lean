import Langlands.Endoscopy.Generic.KernelCosets

/-! # Pullback of kernel matching along a surjection of row indices -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis

universe o i j y z

/-- One may add auxiliary choices to every row when the distributions are
unchanged by these choices. -/
def ReindexKernelStatement : Prop :=
  ∀ {I : Type i} {J : Type j} {Y : Type y} [TopologicalSpace Y]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z]
    (q : J → I) (A : J → Distribution Y) (B : J → Distribution Z)
    (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z)) (γ : ℂ),
    Function.Surjective q →
    (∀ j k, q j = q k → A j = A k) → (∀ j k, q j = q k → B j = B k) →
    (∀ s : I → J, Function.RightInverse s q → KernelMatching.{o} (A ∘ s) (B ∘ s) T U γ) →
    KernelMatching.{o} A B T U γ

end Langlands.Endoscopy.Generic
