import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionChartComparison

/-! # Coefficients in the dynamic compact chart of a semistandard section -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

/-- Inclusion of the coefficient spaces of two irreducible smooth
representations determines an equivalence of the representations. -/
theorem nonempty_equiv_of_coefficientFunctionSpace_le
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hcof : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
    {A B : SmoothRep.{0, u, uV} ℂ H} (hA : A.IsIrreducible) (hB : B.IsIrreducible)
    (hle : coefficientFunctionSpace A ≤ coefficientFunctionSpace B) :
    Nonempty (A.representation.Equiv B.representation) := by
  by_contra hn
  let family : Bool → SmoothRep.{0, u, uV} ℂ H := fun b => bif b then A else B
  have hirr (b : Bool) : (family b).IsIrreducible := by
    cases b
    · exact hB
    · exact hA
  have hne (b c : Bool) (e : Nonempty ((family b).representation.Equiv (family c).representation)) :
      b = c := by
    cases b <;> cases c
    · rfl
    · exact (hn ⟨(Classical.choice e).symm⟩).elim
    · exact (hn e).elim
    · rfl
  have hd : Disjoint (coefficientFunctionSpace (family true))
      (coefficientFunctionSpace (family false)) :=
    (iSupIndep_coefficientFunctionSpace family hirr hne).pairwiseDisjoint
      (show true ≠ false by decide)
  have hdis : Disjoint (coefficientFunctionSpace A) (coefficientFunctionSpace B) := hd
  let : IsSimpleModule (MonoidAlgebra ℂ H) A.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule A.representation).mp hA
  let : Nontrivial A :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) A.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : SmoothDual A.representation, ℓ.val v ≠ 0 := by
    by_contra! h
    apply hv
    apply smoothBidual_injective_of_compact_cofinal hcof A.representation A.isSmooth
    apply Subtype.ext
    apply LinearMap.ext
    intro ℓ
    change ℓ.val v = ℓ.val 0
    rw [h, map_zero]
  have hf := matrixCoefficient_mem_coefficientFunctionSpace A ℓ v
  have hzero := Submodule.disjoint_def.mp hdis _ hf (hle hf)
  apply hℓ
  have he := congrFun hzero (1 : H)
  change ℓ.val (A.representation 1 v) = 0 at he
  rwa [map_one, Module.End.one_apply] at he

end Langlands.HarishChandraSchwartz

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence ActualConjugateLeviV3

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p) (r : CocharacterPresentation hG p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

local instance sectionParabolicLocallyCompact (p₀ : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p₀) := (isClosed_parabolic p₀).locallyCompactSpace

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "A₀" => dynamicInducing r (baseRepresentative m π).val.obj
set_option hygiene false in
local notation "Az[" z "]" => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv z

variable (v : smoothOrbitSections m d π)

/-- Take the compact restriction of a literal smooth section and use the
fixed chart of its dynamic presenting parabolic. -/
def dynamicCompactSection (z : Fin (rationalImageRank m.scheme) → Circle) :
    ActualCommonLeviCompactTensor.compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq A₀ :=
  sourceChartEquiv m d π r (orbitCompactRestriction m d π v.val z)

/-- Changing the fixed compact chart preserves finite smooth sections. -/
theorem dynamicCompactSection_mem_finiteSmoothFamilies :
    dynamicCompactSection m d r π v ∈ finiteSmoothFamilies _ _ := by
  exact (mem_finiteSmoothFamilies_linearEquiv_iff
    (orbitCompactRestriction m d π v.val) (sourceChartEquiv m d π r)).mpr v.property.2

variable (D : LeviNormalization χ (dynamicInducing r π.obj))

set_option maxHeartbeats 4200000 in
/-- The dynamic compact chart of a section gives the intrinsic orbit
coefficient at the corresponding unitary twist. -/
theorem coefficientMap_dynamicCompactSection
    (z : Fin (rationalImageRank m.scheme) → Circle) :
    coefficientMap χ hG A₀ D K d.isCompact P₀ (1 * dynamicParameter m r z)
      ((unitaryChart χ hG A₀ K d.isCompact P₀ (1 * dynamicParameter m r z)).symm
        (dynamicCompactSection m d r π v z)) =
    CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) (Az[z]).val.obj
      K d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG) (RationalSemistandard.parabolic_modularCharacter hG m r d)
      (Az[z]).val.property.2 (v.val (Az[z])) := by
  let A := Az[z]
  let D' := representativeNormalization m r π D A
  let w := (sourceFiberEquiv r d A.val.obj).symm (v.val A)
  rw [dynamicCompactSection, orbitCompactRestriction_apply,
    sourceChartEquiv_parameterFiber, LinearEquiv.symm_apply_apply]
  have h := representativeTransport_coefficientMap χ hG K d.isCompact P₀ D' D
    1 (1 * dynamicParameter m r z) (sourceTwistEquiv m π r z 1) w
  refine h.trans ?_
  have h' := coefficientMap_sourceFiberEquiv r d A.val.obj
    (RationalSemistandard.parabolic_modularCharacter hG m r d) A.val.property.2 D' w
  refine h'.symm.trans ?_
  exact congrArg _ ((sourceFiberEquiv r d A.val.obj).apply_symm_apply (v.val A))

section Weyl

variable {q : SemistandardSpectralIndex i}
  (m' : LeviModel q) (d' : CompactData q) (rq : CocharacterPresentation hG q)
  (hP : torusCentralizer i ≤ p.levi) (n : CompactLift (p := p) (q := q) hP K)
  (hK : d'.compact = K)
  (T : ComparisonFamily m d hP n π)
  (hT : IsActualFamily m d d' hP n π r rq hK D T)
  (A : UnitaryOrbitRepresentative m.normCharacters π)

set_option hygiene false in
local notation "A'" => (conjugateRepresentative hP K n m m' π A).val.obj

include hT in
set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual Weyl comparison preserves the intrinsic coefficient maps
at the compact scale shared by the two semistandard parabolics. -/
theorem coefficientMap_actualFamily (w : orbitFiber A.val) :
    CompactInduction.coefficientMap (decomposition q) (isClosed_radical q) A'
      d'.compact d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG) (RationalSemistandard.parabolic_modularCharacter hG m' rq d')
      (conjugateRepresentative hP K n m m' π A).val.property.2 (T A w) =
    CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) A.val.obj
      K d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG) (RationalSemistandard.parabolic_modularCharacter hG m r d)
      A.val.property.2 w := by
  obtain ⟨hB, hi, Dg, U, hU⟩ := hT.2 A
  obtain ⟨-, -, -, -, -, hPCF⟩ := U.property
  obtain ⟨-, hcoef, -⟩ := hPCF 1
  rw [eq_of_heq hU]
  have h := coefficientMap_comparisonAtOne r rq d d' hP n hK A.val.obj
    (RationalSemistandard.parabolic_modularCharacter hG m r d)
    (RationalSemistandard.parabolic_modularCharacter hG m' rq d') A.val.property.2
    (conjugateRepresentative hP K n m m' π A).val.property.2
    (normalizationAt D _ hB hi) Dg (by with_reducible exact U.val)
    (by with_reducible exact hcoef) w
  exact h

include hT in
set_option maxHeartbeats 4200000 in
/-- At an irreducible point the coefficient identity of the actual Weyl
comparison gives an equivalence of the two normalized inductions. -/
theorem nonempty_equiv_normalizedInduction_of_actualFamily
    (hI : ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
      A.val.obj).IsIrreducible)
    (hI' : ((normalizedInductionFunctor (decomposition q) (isClosed_radical q)).obj
      A').IsIrreducible) :
    Nonempty (((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
      A.val.obj).representation.Equiv
      ((normalizedInductionFunctor (decomposition q) (isClosed_radical q)).obj A').representation) := by
  apply nonempty_equiv_of_coefficientFunctionSpace_le
    (compactOpenCofinal_of_nonarchimedean (rationalPoints G)) hI hI'
  intro f hf
  rw [coefficientFunctionSpace_eq_map] at hf ⊢
  obtain ⟨g, hg, hgf⟩ := hf
  have h₀ := CompactInduction.range_coefficientMap (decomposition p) (isClosed_radical p)
    A.val.obj K d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
    (RationalSemistandard.ambient_modularCharacter hG)
    (RationalSemistandard.parabolic_modularCharacter hG m r d) A.val.property.2
  have h₁ := CompactInduction.range_coefficientMap (decomposition q) (isClosed_radical q)
    A' d'.compact d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
    (RationalSemistandard.ambient_modularCharacter hG)
    (RationalSemistandard.parabolic_modularCharacter hG m' rq d')
    (conjugateRepresentative hP K n m m' π A).val.property.2
  obtain ⟨w, hw⟩ := h₀.ge hg
  have hw' := coefficientMap_actualFamily m d r π D m' d' rq hP n hK T hT A w
  exact ⟨g, h₁.le ⟨T A w, hw'.trans hw⟩, hgf⟩

section Parameter

variable (E : smoothOrbitSections m d π ≃ₗ[ℂ]
    smoothOrbitSections m' d' (conjugateBase hP K n π))
  (hE : Realizes m m' d d' hP n π T E)
  (z : Fin (rationalImageRank m'.scheme) → Circle)

set_option hygiene false in
local notation "w" => (conjugateUnitaryCoordinates m m' hP K n).symm z
set_option hygiene false in
local notation "Π" => conjugateBase hP K n π
set_option hygiene false in
local notation "At" => unitaryOrbitParameterRepresentative m'.normCharacters (Π)
  m'.unitaryCoordinates.toMulEquiv z

include hT hE in
set_option maxHeartbeats 4200000 in
/-- The two smooth sections of a realizing family have the same
coefficient at corresponding circle parameters. -/
theorem coefficientMap_realizingFamily_parameter :
    CompactInduction.coefficientMap (decomposition q) (isClosed_radical q) (At).val.obj
      d'.compact d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG m' rq d')
      (At).val.property.2 ((E v).val (At)) =
    CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) (Az[w]).val.obj
      K d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG m r d) (Az[w]).val.property.2
      (v.val (Az[w])) := by
  let ASource := Az[w]
  let ATarget := conjugateRepresentative hP K n m m' π ASource
  let a := conjugateParameterInducingEquiv m m' hP K n π z
  have hc := (E v).property.1 ATarget (At) a
  have he : (E v).val ATarget = T ASource (v.val ASource) := eq_of_heq (hE v ASource)
  rw [hc, he]
  refine (CompactInduction.coefficientMap_transport (decomposition q) (isClosed_radical q)
    (isClosed_parabolic q) d'.compact d'.isCompact d'.factorization_mem
    (RationalSemistandard.ambient_modularCharacter hG)
    (RationalSemistandard.parabolic_modularCharacter hG m' rq d') d'.projection_continuous
    ATarget.val.property.2 (At).val.property.2 a (T ASource (v.val ASource))).trans ?_
  exact coefficientMap_actualFamily m d r π D m' d' rq hP n hK T hT ASource (v.val ASource)

end Parameter

end Weyl

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
