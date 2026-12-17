import Langlands.Geometry.Perverse.OpenIntermediate
import Langlands.Geometry.Perverse.OpenHeartProof
import Langlands.Geometry.Perverse.IntermediateExtensionProof

/-! # Intermediate extension on open subschemes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Use the abelian structure of the middle heart with its inherited zero morphisms. -/
@[instance_reducible] def abelianMiddle (F : Type u) [Field F] (hF : IsFiniteOrGeometric F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hne : ringChar F ≠ ℓ)
    (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a] :
    Abelian (Heart ℓ X) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  exact (middleTStructure ℓ X (hasMiddleCut F hF ℓ hne X a 0)).abelianHeartFullSubcategory

set_option maxHeartbeats 1000000 in
theorem openIntermediate : OpenIntermediateStatement.{u} := by
  intro F _ hF ℓ _ hne X U a _ _ j _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, _, h, L, R, l, r, hl, hr⟩ := openHeart F hF ℓ hne X U a j
  obtain ⟨I, π, ι, hfac, hI⟩ :=
    intermediateExtension _ _ (restrictHeart ℓ j h) L R l r
  exact ⟨h, I, hI, L, R, l, r, π, ι, hl, hr, hfac⟩

end Langlands.Geometry.Perverse
