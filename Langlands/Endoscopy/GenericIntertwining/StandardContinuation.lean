import Langlands.Endoscopy.GenericIntertwining.StandardDomain
import Langlands.Representation.Plancherel.DynamicContinuationOpenFullDomain
import Langlands.Representation.Plancherel.DynamicCommonLeviCompositionProof
import Langlands.Representation.Plancherel.DynamicCommonLeviFactorizationProof
import Langlands.Representation.Plancherel.ContinuedIntertwiningComposition
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Continued standard operators on a common domain at the middle Levi -/

set_option maxHeartbeats 600000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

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
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ₀ ψ₁ ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ}
    {h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ}
    {h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ}
    {C : CompactModel i} {A : SmoothRep.{0, u, uV} ℂ (levi χ)}
    {D : Set (unramifiedCharacters (normCharacters χ))}

namespace CompactModel

/-- One compact continuation, recording its precise convergence region so
that several pairs can start from the same open set. -/
structure PairOn (C : CompactModel i)
    (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (D : Set (unramifiedCharacters (normCharacters χ))) where
  modulus : SquaredModulusCompatibility (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
    (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁)
  converges : D ⊆ pairFullDomainRegion χ C.K C.compact ψ₀ h₀ ψ₁ A
  presentation : PairContinuation χ C.level.reductive C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀)
    ψ₁ h₁ (C.iwasawa ψ₁) modulus A D converges

namespace PairOn

variable (ho : IsOpen D) (hn : D.Nonempty)

include C in
private theorem split (hs : OnTorus i ψ₀) (ht : OnTorus i ψ₁)
    (he : Dynamic.centralizer ψ₀ = Dynamic.centralizer ψ₁) : SplitsAlong C.K ψ₀ ψ₁ := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := ht
  obtain ⟨d, hd, hp⟩ := C.level.parabolics
  let _ := C.level.reductive.smooth
  apply specialCompactSplitsAlong C.level.reductive C.level.torus hd C.K C.level.representatives hp
  intro α hα
  exact latticePairing_eq_zero_iff_of_centralizer_eq C.level.torus.isSplitSubtorus.1 i s t he α hα.2

include ho hn in
/-- Construct a presentation on any nonempty open subset of the pair domain. -/
theorem nonempty (hs : OnTorus i ψ₀) (ht : OnTorus i ψ₁)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
    (hD : D ⊆ pairFullDomainRegion χ C.K C.compact ψ₀ h₀ ψ₁ A) :
    Nonempty (C.PairOn h₀ h₁ A D) := by
  have hG := C.level.reductive
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  have hδ : SquaredModulusCompatibility (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
      (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁) := by
    obtain ⟨s, rfl⟩ := hs
    obtain ⟨t, rfl⟩ := ht
    exact squaredModulus_of_centralSplitTorusCharacter χ i s h₀ t h₁
      centralSplitTorusCharacter hG C.level.torus
  exact ⟨hδ, hD, pairContinuation χ hG C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀)
    ψ₁ h₁ (C.iwasawa ψ₁) hδ A D hD ho hn subset_rfl
    (pairCompactRationalOn_of_isOpen_subset hG χ ψ₀ ψ₁ h₀ h₁ a ha C.K C.compact
      (C.iwasawa ψ₀) (C.iwasawa ψ₁) hδ A hadm hfin hD ho)⟩

variable (p : C.PairOn h₀ h₁ A D)

/-- The ambient normalized-induction map on the regular region. -/
def operator (z : p.presentation.regularRegion) :=
  continuedFamily χ C.level.reductive C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀) ψ₁ h₁ (C.iwasawa ψ₁)
    p.modulus A D p.converges p.presentation ho hn subset_rfl z

theorem operator_agrees (z : D) :
    p.operator ho hn ⟨z.val, p.presentation.subset_regularRegion z.property⟩ =
      pairFamily χ C.K C.compact ψ₀ h₀ ψ₁ h₁ p.modulus A ⟨z.val, p.converges z.property⟩ :=
  continuedFamily_agrees χ C.level.reductive C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀) ψ₁ h₁ (C.iwasawa ψ₁)
    p.modulus A D p.converges p.presentation ho hn subset_rfl z

/-- For distance-additive parabolics the three ambient continuations
compose wherever all three presentations are regular. -/
theorem operator_comp (q : C.PairOn h₁ h₂ A D) (r : C.PairOn h₀ h₂ A D)
    (ht₀ : OnTorus i ψ₀) (ht₁ : OnTorus i ψ₁) (ht₂ : OnTorus i ψ₂)
    (hd : IsDistanceAdditive ψ₀ ψ₁ ψ₂)
    (z : ↥(p.presentation.regularRegion ∩ q.presentation.regularRegion ∩
      r.presentation.regularRegion)) :
    r.operator ho hn ⟨z.val, z.property.2⟩ =
      (q.operator ho hn ⟨z.val, z.property.1.2⟩).comp
        (p.operator ho hn ⟨z.val, z.property.1.1⟩) := by
  have hG := C.level.reductive
  let _ := hG.smooth
  refine continuedInductionIntertwiner_comp_of_eqOn (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG)
    (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ₀ hG)
    (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁)
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ₁ hG)
    (commonDecomposition χ ψ₂ h₂) (radical_isClosed ψ₂)
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ₂ hG)
    C.K C.compact (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ₀)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ₁)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ₂)
    (C.iwasawa ψ₀) (C.iwasawa ψ₁) (C.iwasawa ψ₂)
    (commonProjection_continuous χ ψ₀ h₀) (commonProjection_continuous χ ψ₁ h₁)
    (commonProjection_continuous χ ψ₂ h₂) (parameterHomeomorph χ)
    (DynamicOppositeCanonicalScalar.normCharacters_continuous χ) A
    (fun x : D => pairFamily χ C.K C.compact ψ₀ h₀ ψ₁ h₁ p.modulus A
      ⟨x.val, p.converges x.property⟩)
    (fun x : D => pairFamily χ C.K C.compact ψ₁ h₁ ψ₂ h₂ q.modulus A
      ⟨x.val, q.converges x.property⟩)
    (fun x : D => pairFamily χ C.K C.compact ψ₀ h₀ ψ₂ h₂ r.modulus A
      ⟨x.val, r.converges x.property⟩)
    p.presentation q.presentation r.presentation ho hn subset_rfl ho hn subset_rfl ho hn subset_rfl
    ho hn subset_rfl subset_rfl subset_rfl ?_ z
  intro x hx
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  exact conditionalDynamicCommonLeviComposition distanceAdditiveRadicalFactorization hG χ
    C.K C.compact ψ₀ ψ₁ ψ₂ h₀ h₁ h₂ hd (split (C := C) ht₀ ht₁ (h₀.trans h₁.symm))
    (split (C := C) ht₁ ht₂ (h₁.trans h₂.symm)) p.modulus q.modulus r.modulus A x
    (p.converges hx) (q.converges hx) (r.converges hx) f

end PairOn
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
