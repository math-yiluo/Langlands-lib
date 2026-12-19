import Langlands.Endoscopy.Weighted.SimplyConnectedLevi
import Langlands.Endoscopy.Weighted.LeviTorusHeight
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.Endoscopy.Weighted.CoverHeightReductionStatement

/-! # Actual heights on the simply connected Levi cover from integral models

The theorem `coverHeightReduction` proves `CoverHeightReductionStatement`: reductive models of
the preimages `L_sc ⊇ R_sc` in the simply connected cover (`CoverLeviModelStatement`) and the
Iwasawa decomposition along a cocharacter (`LeviCocharacterIwasawaStatement`) give actual height
data on `L_sc` (`CoverHeightStatement`). The height data are built by `LeviTorus.heightData`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Reduction of the actual heights on the cover** (Waldspurger §4.4, pp. 144 and 147):
`CoverLeviModelStatement` and `LeviCocharacterIwasawaStatement` imply `CoverHeightStatement`. -/
theorem coverHeightReduction : CoverHeightReductionStatement.{u, v, w, w'} := by
  intro hM hI F _ _ _ _ G M _ X B U m T H _ _ i j P C L UD hK ho E _ _ _ A₀ i₀ R Rr V Q FLv UL hKL hoL
    CL CA Us hKs hos
  have htL : (L.tR ≫ FLv.rL) ≫ FLv.incl = C.t := by
    rw [Category.assoc, FLv.inLevi, L.torus]
  have hνL : (CommGroupScheme.groupHom FLv.ν ≫ V.fM ≫ FLv.rL) ≫ FLv.incl =
      CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀ := by
    rw [Category.assoc, Category.assoc, FLv.inLevi, V.inLevi]
    rfl
  have hA : (torusCentralizer ((CommGroupScheme.groupHom FLv.ν ≫ V.fM ≫ FLv.rL) ≫
      FLv.incl)).IsRepresentedBy FLv.incl := by
    rw [hνL, torusCentralizer_gm_eq_dynamicCentralizer]
    exact FLv.represents
  have hB : (torusCentralizer (V.fM ≫ FLv.rL ≫ FLv.incl)).IsRepresentedBy
      (FLv.rL ≫ FLv.incl) := by
    rw [FLv.inLevi, V.inLevi]
    exact V.centralizer
  have hRs : ((SubgroupFunctor.range (FLv.rL ≫ FLv.incl)).comap (CL.π ≫ CL.d)).IsRepresentedBy
      (CL.rIncl ≫ CL.incl) := by
    rw [FLv.inLevi]
    exact CL.preimageR
  obtain ⟨ℒ, ℛ, hℒ, hℛ, hom, hpre, hlev⟩ := hM C.model C.reductive C.t C.maximal.1
    C.torusModel C.torusReductive ⟨C.torusIntegral⟩ CL.d CL.π CL.isCover FLv.incl
    (L.tR ≫ FLv.rL) htL isSplitTorus_gm (CommGroupScheme.groupHom FLv.ν ≫ V.fM ≫ FLv.rL) hA
    FLv.rL L.tR rfl V.split V.fM hB CL.incl CL.rIncl CL.preimage hRs
  have hKs' : Us.K = ℒ.integralPoints := by
    rw [hKs, hKL, hK, ← hpre, Subgroup.comap_comap, CL.comm]
    congr 1
  have : Smooth CL.levi.X.hom := smooth_of_isReductive_model ℒ hℒ
  have : ConnectedSpace CL.levi.X.left := connectedSpace_of_isReductive_model ℒ hℒ
  have : IsAffine CL.levi.X.left := isAffine_of_isAffineHom CL.levi.X.hom
  have : IsAffine CL.small.X.left := isAffine_of_isAffineHom CL.small.X.hom
  have htwist : ∀ x, rationalPoints.map CL.rIncl ((MulEquiv.refl _) x) =
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))).ad Us.origin
        (rationalPoints.map CL.rIncl x) := by
    intro x
    rw [hos]
    change _ = ((TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))).chart 1).symm
      ((TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))).rightChart 1 _)
    rw [eq_comm, Equiv.symm_apply_eq]
    change (1 : rationalPoints CL.levi) *
        (MulEquiv.refl (rationalPoints CL.levi)) (rationalPoints.map CL.rIncl x) =
      rationalPoints.map CL.rIncl ((MulEquiv.refl (rationalPoints CL.small)) x) * 1
    simp
  refine ⟨CA.Vs.heightData hI Us ℒ ℛ hℒ hℛ hom hKs' hlev htwist, rfl, rfl,
    CA.Vs.realizesPairing, CA.Rrs.realizesUnipotent_chamberUnipotent CA.Vs.f⟩

end Langlands.Endoscopy.Weighted
