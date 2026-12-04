import Langlands.Representation.Plancherel.DynamicRegularUnitaryInduction
import Langlands.Representation.Plancherel.ParabolicDenseRegularUnitaryTwists
import Langlands.Representation.Plancherel.ActualCommonLeviUnitaryThreshold
import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceReduction

/-! # Regular unitary twists on the actual dynamic Levi -/

noncomputable section

set_option maxHeartbeats 400000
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

open DynamicCommonLeviPresentations UnramifiedOperatorFamily
attribute [local instance] DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

section EqualSubgroups

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  {M M' : Subgroup H}

private theorem isNormalizerRegular_of_representationOfEq (e : M' = M)
    (B : SmoothRep.{0, u, uV} ℂ M) (h : IsNormalizerRegular (representationOfEq e B)) :
    IsNormalizerRegular B := by
  subst M'
  exact h

private theorem hasCentralCharacter_representationOfEq (e : M' = M)
    (B : SmoothRep.{0, u, uV} ℂ M) (ω : Subgroup.center M →* ℂˣ) (hω : B.HasCentralCharacter ω) :
    (representationOfEq e B).HasCentralCharacter
      (ω.comp (Subgroup.centerCongr (subgroupHomeomorphOfEq e).toMulEquiv).toMonoidHom) := by
  subst M'
  intro m v
  exact hω m v

private theorem nontrivial_representationOfEq (e : M' = M)
    (B : SmoothRep.{0, u, uV} ℂ M) [Nontrivial B] : Nontrivial (representationOfEq e B) := by
  subst M'
  exact ‹Nontrivial B›

end EqualSubgroups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
  (ha : IsSplitComponent a) (A : SmoothRep.{0, u, uV} ℂ (levi χ)) [Nontrivial A]

set_option hygiene false in
local notation "twistPres" d:max z:max =>
  (presentationRepresentation χ χ (d).realizes A).twist
    (characterComparison χ χ (d).r (d).realizes (unitaryParameter χ z)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker (parabolicLeviRationalNormCharacters (d).r)
      (characterComparison χ χ (d).r (d).realizes (unitaryParameter χ z)))

omit [Nontrivial A] in
/-- Regularity of the twisted presentation representation is regularity of
the twist on the actual dynamic Levi. -/
theorem isNormalizerRegular_twistObject_of_presentation (d : ParabolicData χ χ T a)
    (z : unitaryUnramifiedCharacters (normCharacters χ))
    (h : IsNormalizerRegular (twistPres d z)) :
    IsNormalizerRegular (twistObject χ (unitaryParameter χ z) A) := by
  have hrep := DynamicCommonLeviStructuralComparison.twistedRepresentation_eq (χ := χ) (ψ := χ)
    (r := d.r) (s := d.realizes) (A := A) (unitaryParameter χ z)
  apply isNormalizerRegular_of_representationOfEq (leviPoints_eq χ χ d.realizes)
  refine isNormalizerRegular_of_iso (SmoothRep.mkIso
    (Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun m => ?_)) h
  apply LinearMap.ext
  intro v
  exact (congrArg (fun f => f v) (congrArg (fun ρ => ρ m) hrep)).symm

include hG ha in
set_option maxHeartbeats 400000 in
/-- The dense regular unitary locus for the twisted presentation
representation of the actual dynamic Levi. -/
theorem exists_denseOpenRegularTwists_presentation
    (ω : Subgroup.center (levi χ) →* ℂˣ) (hω : A.HasCentralCharacter ω) :
    ∃ O : Set (unramifiedCharacters (normCharacters χ)),
      IsDenseOpenUnitaryRegion (parameterScheme χ) O ∧
      ∀ z : unitaryUnramifiedCharacters (normCharacters χ), unitaryParameter χ z ∈ O →
        IsNormalizerRegular (twistPres (parabolicData χ χ hG rfl T a ha) z) := by
  let d := parabolicData χ χ hG rfl T a ha
  have hω' := hasCentralCharacter_representationOfEq (leviPoints_eq χ χ d.realizes) A ω hω
  have := nontrivial_representationOfEq (leviPoints_eq χ χ d.realizes) A
  obtain ⟨O, hO, hReg⟩ := exists_denseOpenRegularTwists d.r hG _ _ hω'
  refine ⟨O, hO, fun z hz => ?_⟩
  have hReg' := hReg z hz
  dsimp only at hReg'
  rw [← characterComparison_parabolicData χ χ d] at hReg'
  exact hReg'

include hG ha in
/-- The dense regular unitary locus in the intrinsic coordinates of the
actual dynamic Levi, with its normalizer in the original ambient group. -/
theorem exists_denseOpenRegularTwists_dynamic
    (ω : Subgroup.center (levi χ) →* ℂˣ) (hω : A.HasCentralCharacter ω) :
    ∃ O : Set (unramifiedCharacters (normCharacters χ)),
      IsDenseOpenUnitaryRegion (parameterScheme χ) O ∧
      ∀ z : unitaryUnramifiedCharacters (normCharacters χ), unitaryParameter χ z ∈ O →
        IsNormalizerRegular (twistObject χ (unitaryParameter χ z) A) := by
  obtain ⟨O, hO, hReg⟩ := exists_denseOpenRegularTwists_presentation χ hG ha A ω hω
  exact ⟨O, hO, fun z hz =>
    isNormalizerRegular_twistObject_of_presentation χ A _ z (hReg z hz)⟩

include hG in
set_option maxHeartbeats 400000 in
/-- The unitary parameter space contains a dense open set on which the
twist is normalizer regular and its induction to the ambient group is
irreducible. -/
theorem exists_denseOpenRegularUnitaryInductions_dynamic
    (C : Subgroup (levi χ)) [C.Normal] (hC : C ≤ Subgroup.center (levi χ))
    [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)]
    (quotientHaar : Measure (levi χ ⧸ C)) [quotientHaar.IsHaarMeasure]
    (hCsplit : IsActualSplitCenter χ C)
    (hA : A.IsIrreducible) (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation quotientHaar)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) :
    ∃ U : Set (unitaryUnramifiedCharacters (normCharacters χ)), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, IsNormalizerRegular (twistObject χ (unitaryParameter χ z) A) ∧
        ((normalizedInductionFunctor (commonDecomposition χ ψ hψ) (radical_isClosed ψ)).obj
          (twistObject χ (unitaryParameter χ z) A)).IsIrreducible := by
  obtain ⟨S, b, hb, hbC⟩ := hCsplit
  obtain ⟨c, _⟩ := hsq.2
  obtain ⟨O, hO, hreg⟩ := exists_denseOpenRegularTwists_dynamic χ hG hb A c.character c.acts
  refine ⟨(unitaryParameter χ) ⁻¹' O, hO.isOpen.preimage
    (ActualCommonLeviCoherence.continuous_unitaryParameter χ), hO.unitary_dense, ?_⟩
  intro z hz
  have hr := hreg z hz
  refine ⟨hr, normalizedInduction_isIrreducible_of_unitary_regular χ A C hC quotientHaar
    hG hsq hA ⟨S, b, hb, hbC⟩ ψ hψ (parameterTransport χ (unitaryParameter χ z)) ?_ hr⟩
  intro m
  exact z.property.2 ((parameterHomeomorph χ).symm m)

end Langlands.Plancherel.DynamicRegularUnitaryInduction
