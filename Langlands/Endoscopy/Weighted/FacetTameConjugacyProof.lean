import Langlands.Endoscopy.Weighted.FacetTameConjugacy
import Langlands.Endoscopy.Weighted.FacetTameConjugacyDescent
import Langlands.Endoscopy.Weighted.FacetTameConjugacySplitting
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SharpCentralizerConjugacyReduction
import Langlands.GroupScheme.Rational.SimplyConnectedCentralizerProductProof
import Langlands.BruhatTits.IntegralModels.UnramifiedModelFamily

/-! # A tame point of the derived cover conjugating the chart torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme GaloisPointComparison Nonstandard GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace TameConjugacy

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem represents_centralizer (hG : IsConnectedReductive G)
    {s : S.toGrp ⟶ G} (hs : IsMaximalTorus s) : (torusCentralizer s).IsRepresentedBy s := by
  let : Mono s.hom.hom.left := hs.2.1.mono
  let : Mono s.hom.hom := Over.mono_of_mono_left _
  exact ⟨inferInstance, (maximalTorusCentralizer F G hG S s hs).symm⟩

/-- Over a splitting field the conjugating point may be taken in the actual image
of the cover. -/
private theorem cover_conjugacy {d : H ⟶ G} {π : J ⟶ H} (hc : IsSimplyConnectedDerivedCover d π)
    {s : S.toGrp ⟶ G} {a : T.toGrp ⟶ G} (hs : IsMaximalTorus s) (ha : IsMaximalTorus a)
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp) :
    ∃ (c : rationalPoints J) (e : S.toGrp ≅ T.toGrp),
      s ≫ (G.innerIso (rationalPoints.map (π ≫ d) c)).hom = e.hom ≫ a := by
  obtain ⟨_, ⟨c, rfl⟩, e, he⟩ := exists_cover_conjugacy_of_maximal_split_centralizers
    maximalSplitTorusConjugacy simplyConnectedCentralizerProduct s a s a d π hc
    (hs.isMaximalSplitTorus hS) (ha.isMaximalSplitTorus hT)
    (represents_centralizer hc.isConnectedReductive hs)
    (represents_centralizer hc.isConnectedReductive ha)
  exact ⟨c, e, he⟩

variable (E : IntermediateField F (SeparableClosure F))
local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F E)

/-- Extend a rational point over an intermediate field to a geometric point. -/
private def extendPoint (G : GroupScheme (Spec (CommRingCat.of F)))
    (c : rationalPoints ((BC).obj G)) : Points K G :=
  G.affinePointMap (CommAlgCat.ofHom E.val) (baseChangeCoeffEquiv F E G c)

private theorem extendPoint_map (f : J ⟶ G) (c : rationalPoints ((BC).obj J)) :
    extendPoint E G (rationalPoints.map ((BC).map f) c) = extendPoint E J c ≫ f.hom.hom := by
  unfold extendPoint
  rw [baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (J.affinePointsTarget_naturality f (CommAlgCat.ofHom E.val)) _

private theorem extendPoint_fixed (c : rationalPoints ((BC).obj J))
    (σ : Gal(K/F)) (hσ : σ ∈ E.fixingSubgroup) : σ • extendPoint E J c = extendPoint E J c := by
  have hc : CommAlgCat.ofHom E.val ≫ CommAlgCat.ofHom σ.toAlgHom = CommAlgCat.ofHom E.val := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun z => ?_
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z.val z.property
  unfold extendPoint
  change J.affinePointMap (CommAlgCat.ofHom σ.toAlgHom)
    (J.affinePointMap (CommAlgCat.ofHom E.val) _) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, hc]

private theorem eval_constant (g : rationalPoints ((BC).obj G)) :
    Lie.affineBaseChangeEquiv F E G K (((BC).obj G).constantPoint g
      ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E K)))) = extendPoint E G g := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, extendPoint, affinePointMap_apply, Over.comp_left,
    baseChangeCoeffEquiv_left]
  rfl

private theorem conjugacy_points (s : S.toGrp ⟶ G) (a : T.toGrp ⟶ G)
    (g : rationalPoints ((BC).obj G)) (e : (BC).obj S.toGrp ≅ (BC).obj T.toGrp)
    (he : (BC).map s ≫ (((BC).obj G).innerIso g).hom = e.hom ≫ (BC).map a) :
    (fun v => extendPoint E G g * v * (extendPoint E G g)⁻¹) ''
        Set.range (fun z : Points K S.toGrp => z ≫ s.hom.hom) =
      Set.range (fun z : Points K T.toGrp => z ≫ a.hom.hom) := by
  have ev (z : Lie.AffinePoints ((BC).obj S.toGrp) K) :
      extendPoint E G g * (Lie.affineBaseChangeEquiv F E S.toGrp K z ≫ s.hom.hom) *
        (extendPoint E G g)⁻¹ = Lie.affineBaseChangeEquiv F E T.toGrp K
          (z ≫ e.hom.hom.hom) ≫ a.hom.hom := by
    have h := congrArg (fun f : (BC).obj S.toGrp ⟶ (BC).obj G =>
      Lie.affineBaseChangeEquiv F E G K (z ≫ f.hom.hom)) he
    change Lie.affineBaseChangeEquiv F E G K
      (z ≫ ((BC).map s ≫ (((BC).obj G).innerIso g).hom).hom.hom) =
      Lie.affineBaseChangeEquiv F E G K (z ≫ (e.hom ≫ (BC).map a).hom.hom) at h
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      comp_innerIso_hom, map_mul, map_mul, map_inv, eval_constant,
      Lie.affineBaseChangeEquiv_target, Lie.affineBaseChangeEquiv_target] at h
    exact h
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (Lie.affineBaseChangeEquiv F E S.toGrp K).surjective z
    exact ⟨_, (ev w).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (Lie.affineBaseChangeEquiv F E T.toGrp K).surjective z
    refine ⟨_, ⟨_, rfl⟩, (ev (w ≫ e.inv.hom.hom)).trans ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

/-- The conjugating point is fixed by the subgroup fixing the common splitting field. -/
theorem exists_fixed_conjugator {d : H ⟶ G} {π : J ⟶ H} (hc : IsSimplyConnectedDerivedCover d π)
    {s : S.toGrp ⟶ G} {a : T.toGrp ⟶ G} (hs : IsMaximalTorus s) (ha : IsMaximalTorus a)
    (hS : IsSplitTorus ((BC).obj S.toGrp)) (hT : IsSplitTorus ((BC).obj T.toGrp)) :
    ∃ c : Points K J, (∀ σ ∈ E.fixingSubgroup, σ • c = c) ∧
      (fun v => (c ≫ (π ≫ d).hom.hom) * v * (c ≫ (π ≫ d).hom.hom)⁻¹) ''
        Set.range (fun z : Points K S.toGrp => z ≫ s.hom.hom) =
      Set.range (fun z : Points K T.toGrp => z ≫ a.hom.hom) := by
  have := hc.isConnectedReductive.smooth
  have := hc.isConnectedReductive.isAffineHom
  have hsE := (maximalTorusBaseChange F E G S s hs.1 hs.2.1).mp hs
  have haE := (maximalTorusBaseChange F E G T a ha.1 ha.2.1).mp ha
  obtain ⟨c, e, he⟩ := cover_conjugacy (hc.baseChange_field («K» := E)) hsE haE hS hT
  refine ⟨extendPoint E J c, extendPoint_fixed E c, ?_⟩
  rw [← extendPoint_map]
  apply conjugacy_points E s a _ e
  rw [Functor.map_comp]
  exact he

end TameConjugacy

open TameConjugacy in
/-- A tame conjugator in the simply connected cover for a chart and an arbitrary
rational maximal torus of its group. -/
theorem facetTameConjugacy : FacetTameConjugacyStatement.{i,x,y,r,u} := by
  intro D R k _ _ N hp hr F _ _ _ _ A B P C t ht H J _ d π hc T _ a ha
  obtain ⟨S, s, hs, he⟩ := TameConjugacy.exists_torus ht
  obtain ⟨E, hE, hS, hT⟩ := common_splitting hp hr hs ha
  obtain ⟨c, hfix, hconj⟩ := exists_fixed_conjugator E hc hs ha hS hT
  refine ⟨c, fun σ hσ => hfix σ (IntermediateField.fixingSubgroup_le hE hσ), ?_⟩
  rw [← hconj, ← he, ← Set.range_comp]
  exact congrArg Set.range (funext (Chart.rechart_point C _))

end Langlands.Endoscopy.Weighted.Facet
