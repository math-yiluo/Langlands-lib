import Langlands.Endoscopy.Principal.PinnedFixedCentralizer
import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality

/-! # Specialization of the pinned fixed centralizer statement to the identity -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Principal

/-- For the identity automorphism the whole group represents the fixed functor.
The centralizer comparison then uses the inclusion of the identity component of `G`. -/
theorem PinnedFixedCentralizerStatement.identity (h : PinnedFixedCentralizerStatement)
    {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    letI : Smooth G.X.hom := p.isConnectedReductive.smooth
    Subgroup.centralizer (Set.range (rationalPoints.map (identityComponentι G))) =
      Subgroup.center (rationalPoints G) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hi : (endomorphismFixedSubgroup (𝟙 G)).IsRepresentedBy (𝟙 G) := by
    refine ⟨inferInstance, ?_⟩
    rw [SubgroupFunctor.range_id, (endomorphismFixedSubgroup_eq_top_iff _).mpr rfl]
  simpa only [Category.comp_id] using h G p (SplitPinning.Iso.refl p) G (𝟙 G) hi

end Langlands.Endoscopy.Principal
