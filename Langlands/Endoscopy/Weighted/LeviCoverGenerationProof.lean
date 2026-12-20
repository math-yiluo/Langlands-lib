import Langlands.Endoscopy.Weighted.LeviCoverGeneration
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Rational.SimplyConnectedCentralizerProductProof
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Torus.CentralizerSmooth

/-! # Rational generation by a Levi and the ambient covering image -/

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme CentralProjection
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The covering image is normal, pulls back to the prescribed image in the Levi,
and together with the Levi accounts for every rational point. -/
theorem leviCoverGeneration : LeviCoverGenerationStatement.{u} := by
  intro F _ G D C R P d π hcover A a ha i j f hi _ hsq hpre J r
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x hx g => ?_⟩
    have hcomm : g * x * g⁻¹ * x⁻¹ ∈ J.range := hcover.exists_comp_eq_commutator g x
    simpa only [inv_mul_cancel_right] using J.range.mul_mem hcomm hx
  · have square (p : rationalPoints P) :
        J (rationalPoints.map j p) = r (rationalPoints.map f p) := by
      simpa only [J, r, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
        congrArg (fun q : P ⟶ G => p ≫ q.hom.hom) hsq
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨rationalPoints.map j p, square p⟩
    · rintro ⟨c, hc⟩
      have hmem :
          c ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
        rw [hpre, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
        exact ⟨x, hc.symm⟩
      obtain ⟨p, hp⟩ := SubgroupFunctor.mem_range.mp hmem
      let : Mono i.hom.hom := hi.1
      refine ⟨p, (cancel_mono i.hom.hom).mp ?_⟩
      exact (square p).symm.trans ((congrArg J hp).trans hc)
  · have factor (g : rationalPoints G) :
        ∃ c : rationalPoints C, ∃ x : rationalPoints R, g = J c * r x := by
      let : IsAffineHom G.X.hom := hcover.isConnectedReductive.isAffineHom
      let : Smooth G.X.hom := hcover.isConnectedReductive.smooth
      let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      obtain ⟨S, s, hs, b, hb⟩ := exists_maximalSplitTorus_extension G a ha
      obtain ⟨Z, k, -, -, hk⟩ :=
        torusCentralizer_hasSmoothClosedRepresentative s hs.isSplitSubtorus inferInstance
      have hle : SubgroupFunctor.range k ≤ SubgroupFunctor.range i := by
        rw [hk.2, hi.2]
        exact torusCentralizer_le_of_factor s a b hb
      obtain ⟨c, z, hg⟩ := simplyConnectedCentralizerProduct F S G Z C D s k d π hcover hs hk g
      have hz : rationalPoints.map k z ∈ r.range := hle _ ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := hz
      refine ⟨c, x, ?_⟩
      rw [hx]
      exact hg
    refine ⟨factor, r.range, J.range, le_rfl, Set.Subset.rfl, top_unique ?_⟩
    intro g _
    obtain ⟨c, x, rfl⟩ := factor g
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨c, rfl⟩))
      (Subgroup.subset_closure (Or.inl ⟨x, rfl⟩))

end Langlands.Endoscopy.Weighted
