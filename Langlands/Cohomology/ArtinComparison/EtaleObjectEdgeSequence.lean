import Langlands.Cohomology.ArtinComparison.EtaleObjectCohomology
import Langlands.Cohomology.ArtinComparison.EffacementExtension
import Langlands.Cohomology.TwoDegreeResolution

/-! # The two-row edge sequence on étale objects -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] HasDerivedCategory.standard

variable (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "Sh" => TopologicalDerivedSections.ModuleSheaf (complexPoints S) R

variable (K : CochainComplex Sh ℕ) (hinj : ∀ i, Injective (K.X i))
  (hex : ∀ i, K.ExactAt (i + 2))

/-- The edge sequences of sections of a two-row complex form a diagram on the
opposite small étale site. -/
def etaleObjectEdgeSequences (n : ℕ) : S.left.Etaleᵒᵖ ⥤ ShortComplex Mod where
  obj U := TwoDegreeResolution.edgeSequence K (sectionsOnEtaleObject S R U.unop) hinj hex n
  map f := TwoDegreeResolution.edgeSequenceMap K _ hinj hex
    (sectionsOnEtaleObjectMap S R f.unop) n
  map_id U := by simp
  map_comp f g := by
    rw [unop_comp, sectionsOnEtaleObjectMap_comp, TwoDegreeResolution.edgeSequenceMap_comp]

/-- Package the objectwise edge sequence as a short complex of presheaves. -/
def etaleObjectEdgeSequence (n : ℕ) : ShortComplex (S.left.Etaleᵒᵖ ⥤ Mod) where
  X₁ := etaleObjectEdgeSequences S R K hinj hex n ⋙ ShortComplex.π₁
  X₂ := etaleObjectEdgeSequences S R K hinj hex n ⋙ ShortComplex.π₂
  X₃ := etaleObjectEdgeSequences S R K hinj hex n ⋙ ShortComplex.π₃
  f := Functor.whiskerLeft _ ShortComplex.π₁Toπ₂
  g := Functor.whiskerLeft _ ShortComplex.π₂Toπ₃
  zero := by
    apply NatTrans.ext
    funext U
    exact ((etaleObjectEdgeSequences S R K hinj hex n).obj U).zero

/-- Étale-local effacement of the two outer rows implies effacement of the
cohomology of sections of the complex in degree `n + 2`. -/
theorem effacedAtComplexPoints_of_etaleObjectEdgeRows (n : ℕ)
    (h₀ : EffacedAtComplexPoints S R (derivedSectionsOnEtaleObjects S R (K.homology 0) (n + 2)))
    (h₁ : EffacedAtComplexPoints S R (derivedSectionsOnEtaleObjects S R (K.homology 1) (n + 1))) :
    EffacedAtComplexPoints S R (etaleObjectEdgeSequence S R K hinj hex n).X₂ := by
  apply effacedAtComplexPoints_of_pointwise_exact S R (etaleObjectEdgeSequence S R K hinj hex n)
  · intro U
    exact TwoDegreeResolution.edgeSequence_exact K (sectionsOnEtaleObject S R U) hinj hex n
  · exact h₀
  · exact h₁

end Langlands.Cohomology.ArtinComparison
