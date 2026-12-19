import Langlands.Endoscopy.Weighted.LeviCoverPosition
import Langlands.Endoscopy.Weighted.LeviCoverCocharacters
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified

/-! # Proof of `LeviCoverPositionReductionStatement` -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- The reductive models of `CoverLeviModelStatement` and the Iwasawa decomposition
`leviCocharacterIwasawa`, applied to a cocharacter of `R_sc` from
`FaceCover.exists_cocharacter`, give the good position of `K_SC` on `L_sc` and the Iwasawa
decomposition of `L_sc(F)`. -/
theorem leviCoverPositionReduction :
    LeviCoverPositionReductionStatement.{u, v, w, w'} := by
  intro hModel F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A Q FLv Cv FC
  have hA : (torusCentralizer ((CommGroupScheme.groupHom FLv.ν ≫ A.V.fM ≫ FLv.rL) ≫
      FLv.incl)).IsRepresentedBy FLv.incl := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    have e : (CommGroupScheme.groupHom FLv.ν ≫ A.V.fM ≫ FLv.rL) ≫ FLv.incl =
        CommGroupScheme.groupHom (FLv.ν ≫ A.V.f) ≫ A.i₀ := by
      simp only [Category.assoc, FLv.inLevi, A.V.inLevi]
      rfl
    rw [e]
    exact FLv.represents
  have hB : (torusCentralizer (A.V.fM ≫ FLv.rL ≫ FLv.incl)).IsRepresentedBy
      (FLv.rL ≫ FLv.incl) := by
    rw [FLv.inLevi, A.V.inLevi]
    exact A.V.centralizer
  have hLs : ((SubgroupFunctor.range FLv.incl).comap (Cv.πD ≫ Cv.d)).IsRepresentedBy FC.incl := by
    rw [FLv.represents.2]
    exact FC.represents
  have hRs : ((SubgroupFunctor.range (FLv.rL ≫ FLv.incl)).comap (Cv.πD ≫ Cv.d)).IsRepresentedBy
      (FC.rS ≫ FC.incl) := by
    rw [FLv.inLevi, FC.inLevi]
    exact Cv.representsR
  obtain ⟨ℒ, ℛ, hℒ, hℛ, ⟨hom⟩, hL, hR⟩ := hModel C.model C.reductive C.t C.maximal.1
    C.torusModel C.torusReductive ⟨C.torusIntegral⟩ Cv.d Cv.πD Cv.isCover FLv.incl
    (L.tR ≫ FLv.rL) (by rw [Category.assoc, FLv.inLevi, L.torus]) isSplitTorus_gm
    (CommGroupScheme.groupHom FLv.ν ≫ A.V.fM ≫ FLv.rL) hA FLv.rL L.tR rfl A.V.split A.V.fM hB
    FC.incl FC.rS hLs hRs
  have hLK : ℒ.integralPoints = Cv.model.integralPoints.comap (rationalPoints.map FC.incl) := by
    rw [← hL, ← Cv.level]
    rfl
  refine ⟨⟨ℒ, hℒ, hLK⟩, ⟨ℛ, hℛ, ?_⟩, ?_⟩
  · rw [← hR, hLK, ← FC.inLevi]
    rfl
  · intro ν' hν' g
    obtain ⟨νs, hZ, hU⟩ := FC.exists_cocharacter ν' hν'
    obtain ⟨hfac, -⟩ := Langlands.GroupScheme.leviCocharacterIwasawa ℒ ℛ FC.rS hℒ hℛ ⟨hom⟩ hR νs hZ
    obtain ⟨x, u, hu, k, hk, rfl⟩ := hfac g
    refine ⟨u, x, k, hU _ hu, ?_, rfl⟩
    rw [hLK] at hk
    exact hk

end Langlands.Endoscopy.Weighted
