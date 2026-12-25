import Langlands.Endoscopy.Cover.QuasiSplit
import Langlands.Endoscopy.Cover.FinitePushoutProof
import Langlands.Endoscopy.Cover.CompactPushoutProof
import Langlands.Endoscopy.Cover.HyperCocycleProof
import Langlands.Endoscopy.Cover.PresentationProof
import Langlands.Endoscopy.Cover.TorusSplittingProof

/-! # Construction of both central extensions on rational points -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality GroupTheory
open GroupScheme.AlgebraicFundamentalGroup

universe u v r

section Pushouts

variable {K X G C : Type*} [CommGroup K] [Group X] [Group G] [Group C]
  [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace C]
  [IsTopologicalGroup K] [IsTopologicalGroup X] [IsTopologicalGroup G]
  [T2Space K] [T2Space X] [T2Space G] [CompactSpace K] [LocallyCompactSpace X]
  (D : GroupExtension K X G) (i : C →* X) (p : C →* G)
  (hc : D.inl.range ≤ Subgroup.center X) (hs : TopologicalGroup.IsSES D.inl D.rightHom)
  (hi : Continuous i) (hp : D.rightHom.comp i = p)

include hc hs hi hp in
/-- The lift is compatible with every finite change of kernel. -/
theorem splitCentralCover : IsSplitCentralCover D i p := by
  refine ⟨inferInstance, inferInstance, inferInstance, hs, hi, hp, hc, ?_⟩
  intro n _ x
  obtain ⟨_,_,_,hcen,he,hm,hv,hk,_⟩ := finitePushout K X G D hc hs n x
  exact ⟨he,hcen,hm,hv.comp hi,hp,hk⟩

include hc hs hi hp in
/-- Surjective changes of compact kernel give both covers with compatible lifts. -/
theorem bothCovers {B : Type*} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] [CompactSpace B] (z : K →ₜ* B)
    (hz : Function.Surjective z) : HasBothCovers D i p z := by
  obtain ⟨ht,h₂,hl,hcen,he,hv,_,_⟩ := compactPushoutAt.{_,_,_,_,0} K X G B D hc hs z
  refine ⟨splitCentralCover D i p hc hs hi hp,hc,hv,?_,?_⟩
  · exact centralPushoutFromOld_surjective D hc (kernelToCenter z) hz
  · exact splitCentralCover (changeKernel D hc z) _ p hcen he (hv.comp hi) hp

end Pushouts

/-- The map on compact kernels is dual to pullback from the cokernel. -/
theorem barToPseudo_surjective (F K : Type u) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (a : Choice F G) :
    Function.Surjective (barToPseudo F K G hG a) := by
  have h := ((algebraicFundamentalGroupComparison F K G hG).1 a (chosenChoice F G hG)).2.2.1
  have hs : Function.Surjective (latticeProjection F K G hG a) :=
    h.2.comp (a.corootImage K).mkQ_surjective
  exact ((hyperCocycle (scLatticeMap F K G a)).2.2.2.2.2 (latticeProjection F K G hG a)
    (latticeProjection_sc F K G hG a) hs).2.1
set_option maxHeartbeats 1400000 in

/-- The covers associated to a quasi-split group. -/
theorem quasiSplit : QuasiSplitStatement.{u,v,r} := by
  intro F K _ _ _ _ _ _ _ _ G hG a
  have hz := barToPseudo_surjective F K G hG.isConnectedReductive a
  refine ⟨hz,?_⟩
  intro H _ _ _ _ _ P e hP W _ _ _ q L J hL hd d f hJ hn y D
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  let : IsTopologicalRing (CommAlgCat.of F F) := inferInstanceAs (IsTopologicalRing F)
  let : T2Space (CommAlgCat.of F F) := inferInstanceAs (T2Space F)
  let : LocallyCompactSpace (CommAlgCat.of F F) := inferInstanceAs (LocallyCompactSpace F)
  have hR := a.isMaximal.1.isConnectedReductive_of_fieldSplitting
  have := hR.smooth
  have := hR.isAffineHom
  have : IsAffine a.torus.toGrp.X.left := isAffine_of_isAffineHom a.torus.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints F a.torus) :=
    GroupScheme.affinePointsIsTopologicalGroup a.torus.toGrp (CommAlgCat.of F F)
  have : T2Space (TorusPoints F a.torus) :=
    GroupScheme.affinePointsT2Space a.torus.toGrp (CommAlgCat.of F F)
  have : LocallyCompactSpace (TorusPoints F a.torus) :=
    GroupScheme.affinePointsLocallyCompactSpace a.torus.toGrp (CommAlgCat.of F F)
  have := hG.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsTopologicalGroup (ReductivePoints F G) :=
    GroupScheme.affinePointsIsTopologicalGroup G (CommAlgCat.of F F)
  have : T2Space (ReductivePoints F G) :=
    GroupScheme.affinePointsT2Space G (CommAlgCat.of F F)
  obtain ⟨hl,he,_,σ,hσ,_⟩ := torusSplitting f q y L J d hL hd hJ hn
  have hh : D.rightHom.comp σ = P.torusMap := hσ.2.1
  refine ⟨σ,hσ,hh,?_⟩
  obtain ⟨ht,h₂,hc,hcen,hes,hi,hp,_⟩ := presentation _ _ _ _ _ _ P D σ hh
    hP.2.1 he hP.2.2.1 hP.2.2.2.1 hσ.1
  refine bothCovers (P.extension D σ hh) ((P.scLift D σ hh).comp e.toMonoidHom)
    (derivedPointsMap F G a) hcen hes (hi.comp e.continuous) ?_ _ hz
  apply MonoidHom.ext
  intro c
  exact (DFunLike.congr_fun hp (e c)).trans (hP.2.2.2.2.2.2.2.1 c)

end Langlands.Endoscopy.Cover
