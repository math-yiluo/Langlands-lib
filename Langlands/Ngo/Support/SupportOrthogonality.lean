import Langlands.Ngo.Support.SupportPartition
import Langlands.Geometry.Perverse.OpenIntermediate

/-! # Local orthogonality of perverse summands of different supports -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- On simple intermediate extensions, the pullback has no perverse
subobject or quotient killed by restriction to the inverse image open.
The restriction on the local scheme is tested in the derived category. -/
def PreservesSimpleBoundary (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : PreservesHeart ℓ g) : Prop :=
  ∀ (U : X.Opens) (h : PreservesHeart ℓ U.ι) (T : Heart ℓ X), Simple T →
    NoBoundary (restrictHeart ℓ U.ι h) T →
    NoBoundary ((heart ℓ Y).ι ⋙ pull ℓ (g ⁻¹ᵁ U).ι) ((restrictHeart ℓ g hg).obj T)

/-- Pullback to an open satisfies the boundary condition. Over any
heart-preserving base change with this condition, the ordinary Hom between
pulled sums of distinct exact supports vanishes. -/
def SupportOrthogonalityStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p] (g : Y ⟶ X),
    (IsOpenImmersion g → ∃ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg) ∧
    ∀ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg →
      ∀ (Z W : Set X) (K L : Heart ℓ X), Z ≠ W →
        ExactSupportSum ℓ Z K → ExactSupportSum ℓ W L →
        ∀ f : (pull ℓ g).obj K.obj ⟶ (pull ℓ g).obj L.obj, f = 0

end Langlands.Ngo.Support
