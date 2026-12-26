import Langlands.Geometry.Building.PrasadApartmentCosetStatement
import Langlands.Geometry.Building.UnramifiedNormIwahoriZeroFixer
import Langlands.Geometry.Building.UnramifiedZeroPointsGaloisStability
import Langlands.Geometry.Building.KPUnramifiedApartmentLift
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelProof
import Langlands.GroupScheme.UnramifiedSubgroupCosetProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.Rational.TensorTorusPoints

/-! # Descent via the connected integral model of the apartment centralizer -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 1400000 in
/-- The whole-apartment zero fixer is the image of a Galois-stable connected
integral subgroup of the torus centralizing the apartment. -/
theorem prasadApartmentCoset : PrasadApartmentCosetStatement.{u} := by
  intro F _ _ _ _ G _ _ T iT hiT B A hcent E
  have : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
    infer_instance
  have hZ : IsTorus B.centralizer.Z :=
    isTorus_of_quasiSplit_torusCentralizer
      quasiSplitTorusCentralizerExistence maximalSplitTorusConjugacy
      ((unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit)
        F (baseChanged F (inertiaFixedField F) G) B.isConnectedReductive)
      B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  obtain ⟨H, j, hj, hjc⟩ := fieldCentralizerRepresentability F T G hiT.isAffineHom iT
  have : IsAffineHom H.X.hom := hjc.isAffineHom
  have : Mono j.hom.hom := hjc.mono_overHom
  let jK := (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map j
  have hjK : IsClosedSubgroup jK := hjc.baseChange _
  have : Mono jK.hom.hom := hjK.mono_overHom
  have hrep : (torusCentralizer B.i).IsRepresentedBy jK := by
    rw [hcent, torusCentralizer_baseChange]
    exact hj.baseChange _
  let e := hrep.isoOfIsRepresentedBy B.centralizer.isRepresentedBy
  have he : e.hom ≫ B.centralizer.j = jK :=
    hrep.isoOfIsRepresentedBy_hom_comp B.centralizer.isRepresentedBy
  have hH : IsTorus (baseChanged F (inertiaFixedField F) H) := IsTorus.of_iso e hZ
  let S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))) :=
    { toGrp := baseChanged F (inertiaFixedField F) H, comm := hH.isCommMonObj }
  have : IsAffineHom S.X.hom := hjK.isAffineHom
  have : IsAffine S.X.left := isAffine_of_isAffineHom S.X.hom
  let L := localTorusSplittingData F S hH
  obtain ⟨N, hN, hconn, hpts⟩ := unramifiedTorusIwahoriModel F S L.L L.splits
  have himage : E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Set.univ) =
      N.integralPoints.map (rationalPoints.map jK) := by
    rw [E.wholeApartmentZeroFixer_eq_centralizerTorusImage B hZ,
      B.centralizerTorusImage_eq_map_iso hZ S hH e 0,
      localTorusFiltration_zero F L.L S hH L.splits, hpts, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro s
    change (s ≫ e.hom.hom.hom) ≫ B.centralizer.j.hom.hom = s ≫ jK.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, he]
  rw [himage]
  refine unramifiedSubgroupCoset F G H j N hN
    (N.hasConnectedFibres_of_geometricallyConnected hconn) ?_
  intro σ u hu
  have hm : rationalPoints.map jK u ∈ E.zeroPoints ⊓ B.pointwiseFixer
      (B.apartmentMap '' Set.univ) := by
    rw [himage]
    exact ⟨u, hu, rfl⟩
  have hm' : rationalConjugate F (inertiaFixedField F) G σ (rationalPoints.map jK u) ∈
      N.integralPoints.map (rationalPoints.map jK) := by
    rw [← himage]
    refine ⟨UnramifiedZeroDatum.rationalConjugate_mem_zeroPoints F G E σ hm.1,
      B.apartment.mem_pointwiseFixer.mpr ?_⟩
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨y, rfl⟩ := (A.apartment σ).surjective x
    have hfix := B.apartment.mem_pointwiseFixer.mp hm.2 (B.apartmentMap y)
      ⟨y, Set.mem_univ y, rfl⟩
    have h := congrArg (A.action σ) hfix
    rw [A.action_smul, A.action_apartmentMap] at h
    exact h
  unfold jK at hm'
  rw [TensorTorusPoints.rationalConjugate_map] at hm'
  obtain ⟨v, hv, hvu⟩ := hm'
  have hv' : v = rationalConjugate F (inertiaFixedField F) H σ u :=
    (cancel_mono jK.hom.hom).mp hvu
  exact hv' ▸ hv

end Langlands.Geometry.Building
