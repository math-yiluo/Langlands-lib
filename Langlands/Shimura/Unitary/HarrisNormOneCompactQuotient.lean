import Langlands.Global.AdelicNormOneQuotientClosedEmbeddingProof
import Langlands.Global.AdelicWeilNormOneQuotientEmbedding
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.GroupScheme.FiniteAlgebraUnitsWeilRestriction
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.Shimura.Unitary.ComplexGroupSchemeSplitting
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre
import Langlands.Shimura.Unitary.GaloisCocharacters
import Langlands.Shimura.Unitary.SimilitudeUnitsEmbedding
import Langlands.Shimura.Unitary.UnitaryGroupSchemeReductive

/-!
# Norm-one quotients of the Harris division groups

The rational unitary and similitude groups embed as closed subgroups of
the restriction of scalars of the division algebra's unit group. Its
compact norm-one adelic quotient gives compact norm-one quotients for
both Harris groups.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

private theorem compactNormOne_of_closedSubgroup {G H : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (f : G ⟶ H) (hf : IsClosedSubgroup f) (hH : CompactSpace (NormOneRationalQuotient ℚ H)) :
    CompactSpace (NormOneRationalQuotient ℚ G) := by
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom H.X.hom := isAffineHom_of_isAffine _
  have : LocallyOfFiniteType G.X.hom := hf.locallyOfFiniteType
  have : CompactSpace (NormOneRationalQuotient ℚ H) := hH
  exact (hasCompactNormOneRationalCover_of_isClosedEmbedding
    (normOneRationalQuotientMap ℚ G H f)
    (normOneRationalQuotientClosedImmersion ℚ G H f hf)
    isClosed_closure.isCompact).compactSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

omit [IsScalarTower E F A] in
instance rationalGroupScheme_locallyOfFiniteType :
    LocallyOfFiniteType D.rationalGroupScheme.X.hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ (D.rationalInvolution.similitudeCoordinateRing D.rationalBasis))))
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

omit [IsScalarTower E F A] in
instance rationalUnitaryGroupScheme_locallyOfFiniteType :
    LocallyOfFiniteType D.rationalUnitaryGroupScheme.X.hom :=
  IsClosedSubgroup.locallyOfFiniteType
    (j := D.rationalUnitaryInclusion)
    (AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion D.rationalBasis
      D.rationalInvolution)

omit [IsScalarTower E F A] in
set_option maxHeartbeats 750000 in
/-- The actual norm-one rational adelic quotients of the unitary and
similitude groups of a Harris division datum are compact. -/
theorem compactNormOneRationalQuotients (hD : D.IsDivision) :
    CompactSpace (NormOneRationalQuotient ℚ D.rationalUnitaryGroupScheme) ∧
      CompactSpace (NormOneRationalQuotient ℚ D.rationalGroupScheme) := by
  have : FiniteDimensional F A := D.finite
  have : Algebra.IsCentral F A := D.central
  have : IsSimpleRing A := D.simple
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  let G := FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
  let H := AffineWeil.groupScheme ℚ F G
  have hG : IsConnectedReductive G :=
    FiniteAlgebraUnits.isConnectedReductive F A (Module.finBasis F A)
  have hGcompact : CompactSpace (NormOneRationalQuotient F G) :=
    (divisionAlgebraUnitsCompactQuotient F A hD hG).1
  have hHcompact : CompactSpace (NormOneRationalQuotient ℚ H) :=
    (AdelicWeilRestriction.hasCompactNormOneRationalCover_of_upper ℚ F G
      (hasCompactNormOneRationalCover_iff_compactSpace.mpr hGcompact)).compactSpace
  let e := FiniteAlgebraUnits.weilRestrictionIso ℚ F A D.rationalBasis (Module.finBasis F A)
  let j := AlgebraInvolution.SchemeModel.toAlgebraUnits D.rationalBasis D.rationalInvolution
  have hj : IsClosedSubgroup j := AlgebraInvolution.SchemeModel.toAlgebraUnits_isClosedImmersion
    D.rationalBasis D.rationalInvolution
  let f : D.rationalGroupScheme ⟶ H := j ≫ e.inv
  have hf : IsClosedSubgroup f := hj.comp_iso e.symm
  have hu : IsClosedSubgroup D.rationalUnitaryInclusion :=
    AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion D.rationalBasis
      D.rationalInvolution
  exact ⟨compactNormOne_of_closedSubgroup (D.rationalUnitaryInclusion ≫ f) (hu.comp hf) hHcompact,
    compactNormOne_of_closedSubgroup f hf hHcompact⟩

variable {Φ : (E →+* ℝ) → (F →+* ℂ)}

/-- The rational similitude group with Harris signature charts is connected reductive. -/
theorem rationalGroupScheme_isConnectedReductive (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    IsConnectedReductive D.rationalGroupScheme := by
  have hsplit : IsConnectedReductive D.complexSplitGroupScheme :=
    DirectProduct.isConnectedReductive_tensor
      (isConnectedReductive_pi_of_isAlgClosed _
        (fun _ => isConnectedReductive_generalLinear ℂ (Fin n)))
      isSplitTorus_gm.isConnectedReductive
  exact IsConnectedReductive.of_fieldExtension (K := ℂ)
    (hsplit.of_iso (D.complexDirectGroupSchemeIso.symm ≪≫ D.complexGroupSchemeIso C))

private theorem compactCanonical_of_normOne (G : GroupScheme (Spec (CommRingCat.of ℚ)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (h : CompactSpace (NormOneRationalQuotient ℚ G)) :
    CompactSpace (RestrictionSplitCentre.CanonicalQuotient ℚ G) := by
  have hs := isSplitComponent_canonicalComponent ℚ G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let := Fintype.ofFinite I
  have hi := canonical_characterRestrict_injective ℚ G centralSplitTorusCharacter hG
  have := canonical_finiteIndex ℚ G hG
  exact (normOneQuotientHomeomorph ℚ G hi
    (canonicalSubgroup_eq_imageSubgroup ℚ G) I e hs.1.2).compactSpace

/-- For the Harris division datum, the canonical quotients by the positive
split centre and principal rational points are compact for both groups. -/
theorem compactCanonicalRationalQuotients
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (hD : D.IsDivision) :
    CompactSpace (RestrictionSplitCentre.CanonicalQuotient ℚ D.rationalUnitaryGroupScheme) ∧
      CompactSpace (RestrictionSplitCentre.CanonicalQuotient ℚ D.rationalGroupScheme) := by
  obtain ⟨hU, hG⟩ := D.compactNormOneRationalQuotients hD
  exact ⟨compactCanonical_of_normOne _ (D.rationalUnitaryGroupScheme_isConnectedReductive C) hU,
    compactCanonical_of_normOne _ (D.rationalGroupScheme_isConnectedReductive C) hG⟩

open PositiveRealTorus in
/-- The unitary quotient by principal points and the similitude quotient by
principal points and positive scalar homotheties are compact. -/
theorem compactScalarAndUnitaryQuotients
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (hD : D.IsDivision) :
    CompactSpace (AdelicGroupPoints.RationalQuotient ℚ D.rationalUnitaryGroupScheme) ∧
      CompactSpace (PositiveRationalQuotient ℚ D.rationalGroupScheme
        (Gm (Spec (CommRingCat.of ℚ)))
        (AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution)) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  let U := D.rationalUnitaryGroupScheme
  let G := D.rationalGroupScheme
  let s := AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
  have hU : IsAnisotropic U :=
    AlgebraInvolution.SchemeModel.unitaryGroupScheme_isAnisotropic D.rationalBasis
      D.rationalInvolution hD
  have hs : IsSplitComponent s :=
    AlgebraInvolution.SchemeModel.scalarTorus_isSplitComponent D.rationalBasis D.rationalInvolution hD
  obtain ⟨hUcompact, hGcompact⟩ := D.compactCanonicalRationalQuotients C hD
  have hunitary : canonicalRationalSubgroup ℚ U = AdelicGroupPoints.rationalSubgroup ℚ U := by
    let T := canonicalTorus ℚ U
    let i := canonicalComponent ℚ U
    have hi := isSplitComponent_canonicalComponent ℚ U
    obtain ⟨I, hI, ⟨e⟩⟩ := hi.1.1.1
    have : IsEmpty I := hU.isEmpty_of_isSplitSubtorus hi.1.1 I e
    let B := (algSpec (CommRingCat.of ℚ)).obj (op (CommAlgCat.of ℚ (Adeles ℚ)))
    let b := ((yonedaGrp.mapIso e).app (op B)).groupIsoToMulEquiv.trans
      (splitTorus.pointsEquiv I B)
    have hbot : imageSubgroup ℚ T U i = ⊥ := by
      refine le_antisymm ?_ bot_le
      rintro _ ⟨x, _, rfl⟩
      have hx : x = 1 := b.injective (Subsingleton.elim _ _)
      rw [hx, map_one]
      exact Subgroup.one_mem _
    change canonicalSubgroup ℚ U ⊔ AdelicGroupPoints.rationalSubgroup ℚ U = _
    rw [canonicalSubgroup_eq_imageSubgroup, hbot, bot_sup_eq]
  have hsim : canonicalRationalSubgroup ℚ G =
      positiveRationalSubgroup ℚ G (Gm (Spec (CommRingCat.of ℚ))) s := by
    change canonicalSubgroup ℚ G ⊔ AdelicGroupPoints.rationalSubgroup ℚ G =
      imageSubgroup ℚ _ G s ⊔ AdelicGroupPoints.rationalSubgroup ℚ G
    rw [imageSubgroup_eq_canonicalSubgroup hs]
  exact ⟨(LeftCosetSpace.congrSubgroupHomeomorph hunitary).compactSpace,
    (LeftCosetSpace.congrSubgroupHomeomorph hsim).compactSpace⟩

end Langlands.Shimura.CentralSimpleUnitaryData
