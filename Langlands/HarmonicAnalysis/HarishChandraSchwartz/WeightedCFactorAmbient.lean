import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorReindex
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorContinuation
import Langlands.Representation.Plancherel.ActualCommonLeviReindexedOperators
import Langlands.Representation.Plancherel.ActualCommonLeviCompactAgreement
import Langlands.Representation.Plancherel.DynamicContinuedGalleryRoundTrip

/-! # The compact c-factors read through the translated common Levi -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option hygiene false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Induction UnramifiedOperatorFamily StandardIntertwining DynamicCommonLeviComposition
  DynamicCommonLeviCompact DynamicCommonLeviContinuation ActualCommonLeviTensor
  DynamicOppositeCanonicalScalar ActualCommonLeviV3 DynamicCommonLeviPresentations

universe u uV

private theorem comp_of_reindex_square
    {V₀ V₁ W₀ W₁ S T : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (r₀ : V₀ ≃ₗ[ℂ] W₀) (r₁ : V₁ ≃ₗ[ℂ] W₁)
    (J : V₀ →ₗ[ℂ] V₁) (J' : W₀ →ₗ[ℂ] W₁)
    (L : S →ₗ[ℂ] W₀) (R : W₁ →ₗ[ℂ] T)
    (h : J'.comp r₀.toLinearMap = r₁.toLinearMap.comp J) :
    R ∘ₗ J' ∘ₗ L =
      R ∘ₗ r₁.toLinearMap ∘ₗ J ∘ₗ r₀.symm.toLinearMap ∘ₗ L := by
  have hJ := (r₀.eq_comp_toLinearMap_symm J' (r₁.toLinearMap.comp J)).mpr h
  exact congrArg (fun A : W₀ →ₗ[ℂ] W₁ => R ∘ₗ A ∘ₗ L) hJ

private theorem comp_reindex_replace
    {V₀ V₁ W₀ W₁ S T : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (r₀ : W₀ →ₗ[ℂ] V₀) (r₁ : V₁ →ₗ[ℂ] W₁)
    (J J' : V₀ →ₗ[ℂ] V₁) (L : S →ₗ[ℂ] W₀) (R : W₁ →ₗ[ℂ] T)
    (h : J = J') :
    R ∘ₗ r₁ ∘ₗ J ∘ₗ r₀ ∘ₗ L = (R ∘ₗ r₁) ∘ₗ J' ∘ₗ (r₀ ∘ₗ L) := by
  simp only [h, LinearMap.comp_assoc]

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] factorCompactAmbientAffine factorCompactLeviAffineHom
  factorCompactLeviAffine factorCompactLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable ActualCommonLeviV3.leviBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
local notation "M" => RationalPointFamily.levi i ν I
local notation "H" => lowerAmbient i ν (rootSet i ν I')
local notation "m" => (n : rationalPoints G)
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
local notation "χ" => χG ≫ (G.innerIso m).hom
local notation "ξ" => CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
local notation "f" => weightedCParameterIso hG hi hν I hζ n
local notation "fα" => factorParameterIso hG hi hν I I' hζ n hn α hα
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
local notation "X" => unramifiedCharacters ν₀

attribute [local instance] factorCompactPointTopology


attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
local notation "hθs" => congrArg Dynamic.centralizer (weightedC_conjugatedCocharacter_eq (i := i) (ζ := ζ) n)
local notation "hξc" => weightedC_factorCentralizer hG hi hν I I' hζ n hn α hα
local notation "j" => leviChange ξ χ (hξc).symm
local notation "ep" => parameterChangeIso ξ χ (hξc).symm
local notation "liftParam" => rationalUnramifiedCharacterRestrict (f).hom
local notation "par" => rationalUnramifiedParameterHomeomorph (fα).symm

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (B : SmoothRep.{0, u, uV} ℂ M) (A : SmoothRep.{0, u, uV} ℂ (levi χ))

local notation "Aα" => conjugateRep hG hi hν I I' hζ n hn α hα B
variable (eB : (SmoothRep.pullback (j) A).representation.Equiv (Aα).representation)

local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ξ)
local notation "D" => cFactorConvergenceRegion hG hi hν I I' hζ n hn α hα K hK B
local notation "U" => pairFullDomainRegion χ K hK θs hθs ξ (A)
local notation "r₀" => commonLeviCompactReindex χ ξ θs hξc hθs K (A) (Aα) eB
local notation "r₁" => commonLeviCompactReindex χ ξ ξ hξc hξc K (A) (Aα) eB
local notation "hθ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
local notation "sq" => squaredModulus_of_centralSplitTorusCharacter χ i (conjugatedCocharacter i ζ n)
  hθs (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) hξc hCST hG hi
local notation "sqα" => squaredModulus_of_centralSplitTorusCharacter ξ i (conjugatedCocharacter i ζ n)
  hθ (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) rfl hCST hG hi
local notation "Jc" => compactFamily χ hG K hK θs hθs f₀ ξ hξc f₁ sq (A)
local notation "Jα" => compactFamily ξ hG K hK θs hθ f₀ ξ rfl f₁ sqα (Aα)

include hG hi hν hζ hn hα eB in
/-- The auxiliary character of a point of the factor convergence region is
the restriction of its lifted translated character, which lies in the full
domain of the translated-base integral. -/
theorem liftParam_mem_factorFullDomain (z : D) : (liftParam) z.val ∈ U := by
  have hJ : par z.val ∈ pairFullDomainRegion ξ K hK θs
      (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm ξ (Aα) :=
    (cFactorPairParameter hG hi hν I I' hζ n hn α hα K hK B z).property
  rw [← weightedC_factorParameter_restrict hG hi hν I I' hζ n hn α hα z.val] at hJ
  exact (commonLeviFullDomain_reindex χ ξ θs ξ hξc hθs K hK (A) (Aα) eB ((liftParam) z.val)).mpr hJ

include hG hi hν hζ hn hα in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem cFactorCompactIntegral_square (z : D) (hw : (liftParam) z.val ∈ U) :
    (Jα (cFactorPairParameter hG hi hν I I' hζ n hn α hα K hK B z)).comp (r₀).toLinearMap =
      (r₁).toLinearMap.comp (Jc ⟨(liftParam) z.val, hw⟩) := by
  have hz' : rationalUnramifiedCharacterRestrict (ep).hom ((liftParam) z.val) ∈
      pairFullDomainRegion ξ K hK θs hθ ξ (Aα) :=
    (commonLeviFullDomain_reindex χ ξ θs ξ hξc hθs K hK (A) (Aα) eB ((liftParam) z.val)).mp hw
  have hpt : (⟨rationalUnramifiedCharacterRestrict (ep).hom ((liftParam) z.val), hz'⟩ :
      ↥(pairFullDomainRegion ξ K hK θs hθ ξ (Aα))) =
      cFactorPairParameter hG hi hν I I' hζ n hn α hα K hK B z :=
    Subtype.ext (weightedC_factorParameter_restrict hG hi hν I I' hζ n hn α hα z.val)
  have hre := commonLeviCompactFamily_reindex χ ξ θs ξ hξc hθs hξc hG K hK f₀ f₁ (A) (Aα) eB
    sq sqα ⟨(liftParam) z.val, hw⟩ hz'
  rw [← hpt]
  exact hre

variable (K' : OpenSubgroup (rationalPoints (lowerAmbient i ν (rootSet i ν I'))))
  (hK' : IsCompact (K' : Set (rationalPoints (lowerAmbient i ν (rootSet i ν I')))))
  (hPK' : ∀ g : rationalPoints (lowerAmbient i ν (rootSet i ν I')),
    ∃ p : DynamicOppositeStandardIntertwining.parabolic
      (lowerCocharacter i ν (rootSet i ν I') ζ n),
    ∃ k : K', g = (p : rationalPoints (lowerAmbient i ν (rootSet i ν I'))) * (k : _))

local notation "Rc" => cFactorCompactRestriction hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
local notation "Lc" => cFactorCompactTranslation hG hi hν I I' hζ n hn α hα K hK hPK B

include hG hi hν hζ hn hα in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- On its convergence region the actual compact c-factor is the
translated-base compact integral between the compact translation and the
lower restriction, read through the two fixed Levi reindexings. -/
theorem cFactorOnCompact_translatedBase (z : D) :
    cFactorOnCompact hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' z =
      Rc z.val ∘ₗ (r₁).toLinearMap ∘ₗ
        Jc ⟨(liftParam) z.val, liftParam_mem_factorFullDomain hG hi hν I I' hζ n hn α hα K hK B A eB z⟩ ∘ₗ
        (r₀).symm.toLinearMap ∘ₗ Lc z.val := by
  let w : U := ⟨(liftParam) z.val,
    liftParam_mem_factorFullDomain hG hi hν I I' hζ n hn α hα K hK B A eB z⟩
  let w' := cFactorPairParameter hG hi hν I I' hζ n hn α hα K hK B z
  have h := cFactorCompactIntegral_square hG hi hν I I' hζ n hn α hα K hK hPK hCST B A eB z w.property
  have hh := comp_of_reindex_square (r₀) (r₁) (Jc w) (Jα w') (Lc z.val) (Rc z.val) h
  exact (cFactorOnCompact_eq hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' z).trans hh

local notation "Vertex" => GalleryVertex χ
local notation "V[" v "]" => CompactInductionPicture (commonDecomposition χ (v : Vertex).val (v : Vertex).property) K A
local notation "x" => (⟨ξ, hξc⟩ : Vertex)
local notation "θ₀" => (⟨θs, hθs⟩ : Vertex)
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
local notation "dₛ" => decomposition (lowerCocharacter i ν (rootSet i ν I') ζ n)
local notation "Bₛ" => SmoothRep.pullback (eₛ).symm B

variable (θ : Vertex) (hθeq : θ.val = θs)

/-- Compact translation into the translated-base source coordinates. -/
def cFactorAmbientInput (z : X) : CompactInductionPicture dM K B →ₗ[ℂ] V[θ] := by
  have h : θ = θ₀ := Subtype.ext hθeq
  subst θ
  exact (r₀).symm.toLinearMap.comp (Lc z)

local notation "L" => cFactorAmbientInput hG hi hν I I' hζ n hn α hα K hK hPK B A eB θ hθeq

set_option maxHeartbeats 3500000 in
/-- The ambient compact translation is polynomial on the entire original
scheme-character space. The final reindexing is independent of the character. -/
theorem cFactorAmbientInput_polynomial :
    IsPolynomialOperatorOn Set.univ (fun z => L z.val) := by
  have h : θ = θ₀ := Subtype.ext hθeq
  subst θ
  exact (cFactorCompactTranslation_polynomial hG hi hν I I' hζ n hn α hα K hK hPK B).postcomp
    (r₀).symm.toLinearMap

/-- The lower restriction from the translated-base target coordinates. -/
def cFactorAmbientOutput (z : X) : V[x] →ₗ[ℂ] CompactInductionPicture dₛ K' Bₛ :=
  (Rc z).comp (r₁).toLinearMap

local notation "R" => cFactorAmbientOutput hG hi hν I I' hζ n hn α hα K hK hPK B A eB K' hK' hPK'
local notation "ι" => rationalPoints.map (Standard.leviHom i ν (rootSet i ν I'))

set_option maxHeartbeats 3500000 in
/-- When the lower compact maps into the ambient compact, the output map is
independent of the parameter. -/
theorem cFactorAmbientOutput_eq (hKL : ∀ k : K', ι (k : rationalPoints H) ∈ K) (z w : X) :
    R z = R w := by
  let r := (r₁).toLinearMap
  have h := cFactorCompactRestriction_eq hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
    hKL z w
  exact congrArg (fun T => T.comp r) h

attribute [local instance] ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

local notation "I[" v "," z "]" => UnramifiedLeviInduction
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) (radical_isClosed (v : Vertex).val)
  (leviNormCharacters χ) (parameterTransport χ z) A

variable (iw : ∀ (v : Vertex) (g : rationalPoints G), ∃ p : parabolic v.val, ∃ k : K,
  g = (p : rationalPoints G) * (k : rationalPoints G))

set_option maxHeartbeats 1000000 in
private theorem cFactorOnCompact_replace (z : D) (J : V[θ₀] →ₗ[ℂ] V[x])
    (hw : (liftParam) z.val ∈ U) (hJ : Jc ⟨(liftParam) z.val, hw⟩ = J) :
    cFactorOnCompact hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' z =
      (Rc z.val ∘ₗ (r₁).toLinearMap) ∘ₗ J ∘ₗ ((r₀).symm.toLinearMap ∘ₗ Lc z.val) :=
  (cFactorOnCompact_translatedBase hG hi hν I I' hζ n hn α hα
    K hK hPK hCST B A eB K' hK' hPK' z).trans
      (comp_reindex_replace (r₀).symm.toLinearMap (r₁).toLinearMap _ J (Lc z.val) (Rc z.val) hJ)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem cFactorOnCompact_continued_aux [Nontrivial A]
    (p : ContinuedPair χ hG K hK θs hθs (iw θ₀) ξ hξc (iw x) A) (z : D)
    (hz : (liftParam) z.val ∈ p.regularRegion)
    (hi₀ : (I[θ₀,(liftParam) z.val]).IsIrreducible) (hi₁ : (I[x,(liftParam) z.val]).IsIrreducible) :
    cFactorOnCompact hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' z =
      (Rc z.val ∘ₗ (r₁).toLinearMap) ∘ₗ p.presentation.continuedOperator ⟨(liftParam) z.val, hz⟩ ∘ₗ
        ((r₀).symm.toLinearMap ∘ₗ Lc z.val) := by
  have hw := liftParam_mem_factorFullDomain hG hi hν I I' hζ n hn α hα K hK B A eB z
  have hJ : Jc ⟨(liftParam) z.val, hw⟩ =
      p.presentation.continuedOperator ⟨(liftParam) z.val, hz⟩ :=
    (continuedPair_eq_fullDomain_on_irreducible χ hG A K hK θs ξ hθs hξc
      (iw θ₀) (iw x) ((liftParam) z.val) p hz hi₀ hi₁ hw).symm
  exact cFactorOnCompact_replace hG hi hν I I' hζ n hn α hα
    K hK hPK hCST B A eB K' hK' hPK' z _ hw hJ

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- On its full domain at a regular irreducible parameter, the actual compact
factor is the continued common-Levi operator between translation and
lower restriction. -/
theorem cFactorOnCompact_continued [Nontrivial A]
    (p : ContinuedPair χ hG K hK θ.val θ.property (iw θ) ξ hξc (iw x) A) (z : D)
    (hz : (liftParam) z.val ∈ p.regularRegion)
    (hi₀ : (I[θ,(liftParam) z.val]).IsIrreducible) (hi₁ : (I[x,(liftParam) z.val]).IsIrreducible) :
    cFactorOnCompact hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' z =
      R z.val ∘ₗ p.presentation.continuedOperator ⟨(liftParam) z.val, hz⟩ ∘ₗ L z.val := by
  have he : θ = θ₀ := Subtype.ext hθeq
  subst θ
  exact cFactorOnCompact_continued_aux hG hi hν I I' hζ n hn α hα
    K hK hPK hCST B A eB K' hK' hPK' iw p z hz hi₀ hi₁

end Langlands.HarishChandraSchwartz.WeakExpansion
