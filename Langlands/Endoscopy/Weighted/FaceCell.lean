import Langlands.Endoscopy.Weighted.LeviCoverCocharacters
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelProof
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {Cv : CentralizerCover L}

namespace CentralizerCover

/-- A model of the cover with the prescribed level and a compatible
maximal torus whose inclusion factors through the preimage of the Levi. -/
structure TorusModel (Cv : CentralizerCover L) where
  S : LocalFieldIntegralModel F Cv.cover
  reductive : IsReductive S.group
  hom : S.Hom C.model (Cv.πD ≫ Cv.d)
  level : S.integralPoints = Cv.model.integralPoints
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  tR : torus.toGrp ⟶ Cv.leviSc
  maximal : IsMaximalTorus (tR ≫ Cv.iR)
  torusModel : LocalFieldIntegralModel F torus.toGrp
  torusReductive : IsReductive torusModel.group
  torusIntegral : torusModel.Hom S (tR ≫ Cv.iR)

/-- The integral maximal torus can be chosen once, before specifying a face. -/
theorem exists_torusModel (Cv : CentralizerCover L) : Nonempty (TorusModel Cv) := by
  obtain ⟨S, hS, ⟨φ⟩, hlev, Ts, ts, g, hts, hg, N, hN, hN'⟩ :=
    simplyConnectedCoverModel C.model C.reductive C.t C.maximal.1 C.torusModel
      C.torusReductive ⟨C.torusIntegral⟩ Cv.d Cv.πD Cv.isCover
  have hle : SubgroupFunctor.range ts ≤
      (SubgroupFunctor.range (L.l ≫ L.p)).comap (Cv.πD ≫ Cv.d) := by
    intro Z x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y ≫ (g ≫ L.tR).hom.hom, ?_⟩
    have he : ts ≫ Cv.πD ≫ Cv.d = (g ≫ L.tR) ≫ L.l ≫ L.p := by
      rw [hg, Category.assoc, L.torus]
    have e := congrArg (fun f => y ≫ f.hom.hom) he
    simp only [Grp.comp_hom_hom, Category.assoc] at e ⊢
    exact e.symm
  obtain ⟨tR, htR⟩ := Cv.representsR.exists_comp_eq ts hle
  rw [← htR] at hts hN'
  exact ⟨⟨S, hS, φ, hlev.symm.trans Cv.level, Ts, tR, hts, N, hN, Classical.choice hN'⟩⟩

namespace TorusModel

variable (D : TorusModel Cv)
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {FLv : FaceLevi Rr V Q}

/-- A cocharacter of the cover model cutting out the preimage of a
face Levi and mapping its unipotent radical into that of the face. -/
structure Cell (FC : FaceCover Cv FLv) where
  χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ D.S.group
  e : D.S.cellLevi χ ≅ FC.group
  incl : e.hom ≫ FC.incl = D.S.cellLeviHom χ
  unipotent : Dynamic.unipotent (D.S.genericCocharacter χ ≫ Cv.πD ≫ Cv.d) =
    Dynamic.unipotent (CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀)

/-- Lift the defining cocharacter up to a central factor and positive
power, then extend the resulting central cocharacter over the integers. -/
theorem exists_cell (FC : FaceCover Cv FLv) : Nonempty (D.Cell FC) := by
  have hls : ((SubgroupFunctor.range FLv.incl).comap (Cv.πD ≫ Cv.d)).IsRepresentedBy
      FC.incl := by
    rw [FLv.represents.2]
    exact FC.represents
  obtain ⟨ν, hZ, hU⟩ := CoverPreimage.exists_preimage_cocharacter Cv.isCover _
    FLv.represents hls
  have hcent : (torusCentralizer (ν ≫ FC.incl)).IsRepresentedBy FC.incl := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact hZ
  obtain ⟨N, hN, ⟨φ⟩, -, -⟩ := IntegralModel.torusCentralizerTorusModel D.S D.reductive
    (D.tR ≫ Cv.iR) D.maximal D.torusModel D.torusReductive ⟨D.torusIntegral⟩ FC.incl
    (D.tR ≫ FC.rS) (by rw [Category.assoc, FC.inLevi]) isSplitTorus_gm ν hcent
  obtain ⟨χ, hχ⟩ := IntegralModel.exists_cocharacter_of_central N hN ν
    (fun _ g => IntegralModel.mem_centralizer_of_isRepresentedBy FC.incl ν hZ g)
  let lam := χ ≫ φ.hom
  have hlam : D.S.genericCocharacter lam = ν ≫ FC.incl := by
    rw [← hχ]
    simp only [lam, IntegralModel.genericCocharacter, Dynamic.baseChangeCocharacter,
      CategoryTheory.Functor.map_comp, Category.assoc, φ.generic_comm]
  have hrep : (Dynamic.centralizer (D.S.genericCocharacter lam)).IsRepresentedBy FC.incl := by
    rw [hlam]
    exact hZ
  have hcell := D.S.isRepresentedBy_cellLeviHom lam
  exact ⟨⟨lam, hcell.isoOfIsRepresentedBy hrep, hcell.isoOfIsRepresentedBy_hom_comp hrep,
    by rw [hlam, Category.assoc, hU]⟩⟩

namespace Cell

variable {D} {FC : FaceCover Cv FLv} (d : D.Cell FC)

instance coverFiniteType (Cv : CentralizerCover L) : LocallyOfFiniteType Cv.cover.X.hom := by
  have : Smooth Cv.cover.X.hom :=
    Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  infer_instance

instance affineHom : IsAffineHom (D.S.cellLevi d.χ).X.hom := by
  have : IsClosedImmersion (D.S.cellLeviHom d.χ).hom.hom.left := D.S.cellLeviHom_closed d.χ
  rw [← (D.S.cellLeviHom d.χ).hom.hom.w]
  infer_instance

instance affine : IsAffine (D.S.cellLevi d.χ).X.left :=
  isAffine_of_isAffineHom (D.S.cellLevi d.χ).X.hom

instance finiteType : LocallyOfFiniteType (D.S.cellLevi d.χ).X.hom := by
  have : IsClosedImmersion (D.S.cellLeviHom d.χ).hom.hom.left := D.S.cellLeviHom_closed d.χ
  rw [← (D.S.cellLeviHom d.χ).hom.hom.w]
  infer_instance

/-- The Levi coordinate of the cell maps to the same point of the
centralizer via the cover or via the given face. -/
theorem levi_map (l : rationalPoints (D.S.cellLevi d.χ)) :
    rationalPoints.map (Cv.πD ≫ Cv.d) (rationalPoints.map (D.S.cellLeviHom d.χ) l) =
    rationalPoints.map FLv.incl (rationalPoints.map FC.π (rationalPoints.map d.e.hom l)) := by
  have he : D.S.cellLeviHom d.χ ≫ Cv.πD ≫ Cv.d = d.e.hom ≫ FC.π ≫ FLv.incl := by
    rw [FC.map, ← Category.assoc d.e.hom, d.incl]
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
    congrArg (fun f => l ≫ f.hom.hom) he

theorem radical_map (t : rationalPoints Cv.cover)
    (ht : t ∈ IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (D.S.genericCocharacter d.χ))) :
    rationalPoints.map (Cv.πD ≫ Cv.d) t ∈
      (Dynamic.unipotent (CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀)).rationalPoints := by
  rw [← d.unipotent]
  exact Dynamic.unipotent_le_comap (D.S.genericCocharacter d.χ) (Cv.πD ≫ Cv.d) _ ht

theorem level_iff (l : rationalPoints (D.S.cellLevi d.χ)) :
    rationalPoints.map (D.S.cellLeviHom d.χ) l ∈ D.S.integralPoints ↔
    rationalPoints.map d.e.hom l ∈ Cv.model.integralPoints.comap (rationalPoints.map FC.incl) := by
  rw [D.level, Subgroup.mem_comap, ← d.incl]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end Cell
end TorusModel
end CentralizerCover
end Langlands.Endoscopy.Weighted
