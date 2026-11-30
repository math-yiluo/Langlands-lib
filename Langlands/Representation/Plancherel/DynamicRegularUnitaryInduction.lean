import Langlands.Representation.Plancherel.ActualCommonLeviAmbientIrreducibility
import Langlands.Representation.Plancherel.ParabolicUnitaryPointIrreducibility
import Langlands.Representation.Plancherel.RegularSquareIntegrableJacquetMultiplicityProof
import Langlands.Representation.Plancherel.DynamicCommonLeviPointAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviDiscreteSeriesOrbitFiniteness
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.BruhatTits.Parabolic.QuotientCompactProof

/-! # Irreducibility of dynamic normalized induction at regular unitary twists -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.DynamicRegularUnitaryInduction

open Aubert.General Aubert.General.RepresentedParabolic Induction HarishChandraSchwartz
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition ActualCommonLeviTensor
open DynamicCommonLeviPresentationComparison DynamicCommonLeviCompact
open DynamicCommonLeviStructuralComparison ActualCommonLeviV3

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

section EqualSubgroups

variable {H : Type u} [Group H] [TopologicalSpace H]

variable [NonarchimedeanGroup H]

/-- Regularity for the literal normalizer does not depend on the presentation of the
subgroup. -/
theorem isNormalizerRegular_representationOfEq {M N : Subgroup H} (e : M = N)
    (B : SmoothRep.{0, u, uV} ℂ N) (hB : IsNormalizerRegular B) :
    IsNormalizerRegular (representationOfEq e B) := by
  subst e
  exact hB

end EqualSubgroups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (C : Subgroup (levi χ)) [hCN : C.Normal] (hC : C ≤ Subgroup.center (levi χ))
  [mC : MeasurableSpace (levi χ ⧸ C)] [bC : BorelSpace (levi χ ⧸ C)]
  (qMeasure : Measure (levi χ ⧸ C)) [hmu : qMeasure.IsHaarMeasure]

section Presentation

variable {P U : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : parameterScheme χ ⟶ P} {a : T.toGrp ⟶ parameterScheme χ} {n : U ⟶ P}
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (r : ParabolicRootPresentation p l a) (s : Realizes χ ψ p l n)

omit [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)] [C.Normal] in
/-- The split-component subgroup of a presentation with the canonical Levi model is the
actual split center. -/
theorem splitComponentRange_map (hlp : l ≫ p = Dynamic.Affine.centralizerHom χ)
    (hCeq : C = (rationalPoints.map a).range.map
      (parameterHomeomorph χ).toMulEquiv.toMonoidHom) :
    (parabolicSplitComponentPointHom r).range.map
      (leviPointComparison χ ψ s).toMulEquiv.toMonoidHom = C := by
  rw [hCeq, MonoidHom.map_range, MonoidHom.map_range]
  congr 1
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change ((leviPointComparison χ ψ s (parabolicLeviPointHomeomorph r (rationalPoints.map a x)) :
    rationalPoints G)) = (parameterHomeomorph χ (rationalPoints.map a x) : rationalPoints G)
  rw [leviPointComparison_coe, parabolicLeviPointHomeomorph_apply_coe, hlp]
  rfl

/-- Square integrability modulo the actual split center gives square integrability of the
presentation's representation modulo its split-component subgroup, for the transported Haar
measure. -/
theorem presentation_isSquareIntegrable (hlp : l ≫ p = Dynamic.Affine.centralizerHom χ)
    (hCeq : C = (rationalPoints.map a).range.map
      (parameterHomeomorph χ).toMulEquiv.toMonoidHom)
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation qMeasure) :
    let Cp := (parabolicSplitComponentPointHom r).range
    let hCp := parabolicSplitComponentPointHom_range_le_center r
    letI : Cp.Normal := Cp.normal_of_le_center hCp
    letI : MeasurableSpace (parabolicLeviPointSubgroup p l ⧸ Cp) := borel _
    haveI : BorelSpace (parabolicLeviPointSubgroup p l ⧸ Cp) := ⟨rfl⟩
    ∃ (μp : Measure (parabolicLeviPointSubgroup p l ⧸ Cp)) (_ : μp.IsHaarMeasure),
      IsSquareIntegrableModCentralSubgroup Cp hCp
        (presentationRepresentation χ ψ s A).representation μp := by
  intro Cp hCp
  let : Cp.Normal := Cp.normal_of_le_center hCp
  let : MeasurableSpace (parabolicLeviPointSubgroup p l ⧸ Cp) := borel _
  have : BorelSpace (parabolicLeviPointSubgroup p l ⧸ Cp) := ⟨rfl⟩
  let e := leviPointComparison χ ψ s
  have hmap : Cp.map e.toMulEquiv.toMonoidHom = C := splitComponentRange_map χ C ψ r s hlp hCeq
  let q := quotientContinuousMulEquiv e C Cp hmap
  let μp : Measure (parabolicLeviPointSubgroup p l ⧸ Cp) := qMeasure.map q.symm
  have hH : μp.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  have hμ : μp.map q = qMeasure := by
    rw [Measure.map_map (map_continuous q).measurable (map_continuous q.symm).measurable]
    convert Measure.map_id
    ext x
    exact q.apply_symm_apply x
  exact ⟨μp, hH, (isSquareIntegrableModCentralSubgroup_comp_iff e C hC Cp hCp hmap qMeasure μp hμ
    A.representation).mpr hsq⟩

include r s in
/-- The irreducibility theorem for one presentation with the canonical Levi model. -/
theorem normalizedInduction_isIrreducible_of_presentation
    (hG : IsConnectedReductive G)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hlp : l ≫ p = Dynamic.Affine.centralizerHom χ)
    (hCeq : C = (rationalPoints.map a).range.map
      (parameterHomeomorph χ).toMulEquiv.toMonoidHom)
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation qMeasure)
    (hi : A.IsIrreducible)
    (z : unramifiedCharacters (normCharacters χ))
    (hw : ∀ m, ‖((parameterTransport χ z).val m : ℂ)‖ = 1)
    (hreg : IsNormalizerRegular (A.twist (parameterTransport χ z).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ z)))) :
    (UnramifiedLeviInduction (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
      (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible := by
  have eP := parabolicPoints_eq χ ψ s
  have eM := leviPoints_eq χ ψ s
  have eU := radicalPoints_eq χ ψ s
  have h : IsSemidirectDecomposition ((SubgroupFunctor.range p).carrier (Over.mk (𝟙 _)))
      (parabolicLeviPointSubgroup p l)
      ((SubgroupFunctor.range (n ≫ p)).carrier (Over.mk (𝟙 _))) := by
    rw [eP, eM, eU]
    exact commonDecomposition χ ψ hψ
  have hU : IsClosed (((SubgroupFunctor.range (n ≫ p)).carrier (Over.mk (𝟙 _))) :
      Set (rationalPoints G)) := by
    rw [eU]
    exact radical_isClosed ψ
  have hP : IsClosed (((SubgroupFunctor.range p).carrier (Over.mk (𝟙 _))) :
      Set (rationalPoints G)) := by
    rw [eP]
    exact DynamicOppositeCanonicalScalar.parabolic_isClosed ψ
  have hr : Continuous h.projection :=
    DynamicCommonLeviContinuation.continuous_projection_of_eq eP eM eU h (commonDecomposition χ ψ hψ)
      (commonProjection_continuous χ ψ hψ)
  have hπ : (presentationRepresentation χ ψ s A).IsIrreducible :=
    (SmoothRep.isIrreducible_pullbackFunctor_obj_iff _ A).mpr hi
  have hCp := parabolicSplitComponentPointHom_range_le_center r
  have : (parabolicSplitComponentPointHom r).range.Normal :=
    (parabolicSplitComponentPointHom r).range.normal_of_le_center hCp
  let : MeasurableSpace (parabolicLeviPointSubgroup p l ⧸
    (parabolicSplitComponentPointHom r).range) := borel _
  have : BorelSpace (parabolicLeviPointSubgroup p l ⧸
    (parabolicSplitComponentPointHom r).range) := ⟨rfl⟩
  obtain ⟨μp, hH, hsq'⟩ := presentation_isSquareIntegrable χ A C hC qMeasure ψ r s hlp hCeq hsq
  have hirr := unramifiedLeviInduction_isIrreducible_of_unitary_regular r hn h hU
    regularSquareIntegrableJacquetMultiplicity.{u, uV}
    RationalPointFamily.rationalReductiveUnimodularity standardCocharacter
    RepresentedParabolic.arbitraryParabolicQuotientCompact hG hP hr
    (presentationRepresentation χ ψ s A) hπ μp hsq'
    (characterComparison χ ψ r s z) (fun m => hw (leviPointComparison χ ψ s m))
    (isNormalizerRegular_representationOfEq eM _ hreg)
  exact (isIrreducible_iff_of_equiv
    (unramifiedInductionComparison χ ψ hψ r s h hU A z)).mp hirr

end Presentation

/-- **Irreducibility at a regular unitary twist, dynamic form** (Waldspurger IV.2.2(i)). -/
theorem normalizedInduction_isIrreducible_of_unitary_regular
    (hG : IsConnectedReductive G)
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation qMeasure)
    (hi : A.IsIrreducible) (hsplit : IsActualSplitCenter χ C)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (w : unramifiedCharacters (leviNormCharacters χ))
    (hw : ∀ m, ‖(w.val m : ℂ)‖ = 1)
    (hreg : IsNormalizerRegular (A.twist w.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) w))) :
    ((normalizedInductionFunctor (commonDecomposition χ ψ hψ) (radical_isClosed ψ)).obj
      (A.twist w.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) w))).IsIrreducible := by
  obtain ⟨T, a, ha, hCeq⟩ := hsplit
  obtain ⟨z, rfl⟩ := (parameterTransport χ).surjective w
  have h2 := normalizedInduction_isIrreducible_of_presentation χ A C hC qMeasure ψ hψ
    (DynamicCommonLeviPresentations.parabolicData χ ψ hG hψ T a ha).r
    (DynamicCommonLeviPresentations.parabolicData χ ψ hG hψ T a ha).realizes hG
    (DynamicCommonLeviPresentations.parabolicData χ ψ hG hψ T a ha).radical
    (DynamicCommonLeviPresentations.parabolicData χ ψ hG hψ T a ha).levi_comp hCeq hsq hi z hw hreg
  exact (isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv _ _
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) _)).mpr h2

omit [C.Normal] [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)] in
/-- Dynamic normalized induction preserves admissibility. -/
theorem normalizedInduction_isAdmissible (hG : IsConnectedReductive G)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) (hA : A.IsAdmissible) :
    ((normalizedInductionFunctor (commonDecomposition χ ψ hψ) (radical_isClosed ψ)).obj
      A).IsAdmissible := by
  have := (BruhatTits.dynamicParabolicQuotientCompact F G hG ψ).2
  exact normalizedInductionFunctor_obj_isAdmissible _ _ (commonProjection_continuous χ ψ hψ) A hA

end Langlands.Plancherel.DynamicRegularUnitaryInduction
