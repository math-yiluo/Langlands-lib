import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryContinuedIdentity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionChainDomain
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCTranslatedLevi
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCompactDual
import Langlands.Representation.Plancherel.ActualCommonLeviV3SquareIntegrableData
import Langlands.Representation.Plancherel.DynamicOppositeUniformNonvanishing

/-! # A square-integrable generic comparison datum on the Levi of an auxiliary cocharacter

For an auxiliary cocharacter `ψ_α` of `θ_s` (whose Levi subgroup is `s·M = n M_I n⁻¹`), the split
central subgroup `C_M` of `M_I(F)` and a Haar measure on `M_I(F)/C_M` are carried to the Levi of
`ψ_α` by conjugation by `n`. Square integrability modulo `C_M` passes to the conjugate `ⁿB`, so
`genericComparisonDataOfSquareIntegrable` applies to `ⁿB` between the parabolics of `θ_s` and of
`ψ_α` (`factorGenericData`). -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open StandardIntertwining UnramifiedOperatorFamily ActualCommonLeviTensor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance auxiliaryGoodSetAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryGoodSetLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryGoodSetLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryGoodSetLeviFiniteType (J : Set (characterLattice T)) :
    LocallyOfFiniteType (Standard.leviScheme i ν J).X.hom :=
  leviScheme_locallyOfFiniteType i ν J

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

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

attribute [local instance] ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "fM" => leviRationalPointHomeomorph i ν I

local instance auxiliaryGoodSetPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

/-! ### The split center and the generic locus on the Levi of one auxiliary cocharacter -/

section FactorCenter

attribute [local instance] ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable
  ActualCommonLeviV3.leviBorel

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "eα" => conjugationEquiv (n : rationalPoints G)
  (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα)
set_option hygiene false in
local notation "Eα" => factorParameterIso hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "Lα" => parameterScheme ψα

/-- The split central subgroup `C_M` of `M_I(F)`, carried to the Levi `Z_G(ψ_α)(F)` by
`m ↦ n m n⁻¹`. -/
def factorCenter : Subgroup (levi ψα) :=
  (CM).map (eα).symm.toMonoidHom

set_option hygiene false in
local notation "Cα" => factorCenter hG hi hν I I' hζ n hn sc α hα

instance factorCenter_normal [(CM).Normal] : (Cα).Normal :=
  Subgroup.Normal.map inferInstance (eα).symm.toMonoidHom (eα).symm.surjective

include hs in
/-- The carried subgroup is central. -/
theorem factorCenter_le_center : Cα ≤ Subgroup.center (levi ψα) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (centerHomOfEquiv (eα).symm ⟨x, hCM hx⟩).property

/-- The carried subgroup is the image of the split component of the parameter scheme of `ψ_α`
obtained from that of `M_I` through `factorParameterIso`. -/
theorem factorCenter_eq_range :
    Cα = (rationalPoints.map (sc ≫ (Eα).inv)).range.map (parameterHomeomorph ψα).toMonoidHom := by
  rw [factorCenter, rationalLeviSplitCenter, Subgroup.map_map,
    MonoidHom.map_range, MonoidHom.map_range]
  congr 1
  apply MonoidHom.ext
  intro x
  change (eα).symm ((fM) (rationalPoints.map sc x)) =
    parameterHomeomorph ψα (rationalPoints.map (sc ≫ (Eα).inv) x)
  apply (eα).injective
  rw [ContinuousMulEquiv.apply_symm_apply, ← factorParameterIso_points hG hi hν I I' hζ n hn α hα]
  congr 1
  rw [← rationalPoints_map_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hs in
/-- The carried subgroup is an actual split center of the Levi of `ψ_α`. -/
theorem factorCenter_isActual : ActualCommonLeviV3.IsActualSplitCenter ψα Cα :=
  ⟨Tc, sc ≫ (Eα).inv, hs.comp_iso (Eα).symm, factorCenter_eq_range hG hi hν I I' hζ n hn sc α hα⟩

theorem factorCenter_map : (Cα).map (eα).toMonoidHom = CM := by
  rw [factorCenter, Subgroup.map_map]
  conv_rhs => rw [← Subgroup.map_id CM]
  congr 1
  exact MonoidHom.ext (eα).apply_symm_apply

variable [(CM).Normal]

set_option hygiene false in
local notation "qE" => quotientContinuousMulEquiv (eα) CM Cα
  (factorCenter_map hG hi hν I I' hζ n hn sc α hα)

instance factorCenterQuotient_measurable : MeasurableSpace (levi ψα ⧸ Cα) := borel _
instance factorCenterQuotient_borel : BorelSpace (levi ψα ⧸ Cα) := ⟨rfl⟩

variable [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mq₀ : Measure (𝐌 ⧸ CM)) [mq₀.IsHaarMeasure]

/-- The quotient Haar measure carried from `M_I(F)/C_M` to the Levi of `ψ_α`. -/
def factorCenterMeasure : Measure (levi ψα ⧸ Cα) := mq₀.map (qE).symm

set_option hygiene false in
local notation "mqα" => factorCenterMeasure hG hi hν I I' hζ n hn sc α hα mq₀

instance factorCenterMeasure_haar : (mqα).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map _ _

include hs in
/-- The carried Haar measure is invariant under inversion. -/
theorem factorCenterMeasure_invInvariant : (mqα).IsInvInvariant := by
  let s := sc ≫ (Eα).inv
  have hs' : IsSplitComponent s := hs.comp_iso (Eα).symm
  have hclosed : IsClosed (Cα : Set (levi ψα)) := by
    rw [factorCenter_eq_range hG hi hν I I' hζ n hn sc α hα]
    exact (parameterHomeomorph ψα).toHomeomorph.isClosedMap _
      (isClosed_range_splitComponent Lα s hs')
  let : IsClosed (Cα : Set (levi ψα)) := hclosed
  let : SecondCountableTopology (rationalPoints Lα) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_secondCountableTopology F Lα
  let : SecondCountableTopology (levi ψα) :=
    (parameterHomeomorph ψα).symm.toHomeomorph.secondCountableTopology
  let : T3Space (levi ψα ⧸ Cα) := inferInstance
  let : (mqα).Regular := inferInstance
  have hmod (z : levi ψα) : Measure.modularCharacter z = 1 :=
    DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one ψα hG z
  let : (mqα).IsMulRightInvariant := Haar.centralSubgroupQuotient_isMulRightInvariant Cα
    (factorCenter_le_center hG hi hν I I' hζ n hn sc hs α hα) hclosed hmod mqα
  exact Langlands.isInvInvariant_of_isMulRightInvariant mqα

include hs in
/-- Square integrability modulo `C_M` transports to the conjugate `ⁿB` on the Levi of `ψ_α`,
modulo the carried center and for the carried measure. -/
theorem factorCenter_isSquareIntegrable (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀) :
    IsSquareIntegrableModCentralSubgroup Cα (factorCenter_le_center hG hi hν I I' hζ n hn sc hs α hα)
      (conjugateRep hG hi hν I I' hζ n hn α hα B).representation mqα := by
  have he : (mqα).map (qE) = mq₀ := by
    rw [factorCenterMeasure, Measure.map_map (map_continuous (qE)).measurable
      (map_continuous (qE).symm).measurable]
    convert Measure.map_id
    ext x
    exact (qE).apply_symm_apply x
  exact (isSquareIntegrableModCentralSubgroup_comp_iff (eα) CM hCM Cα
    (factorCenter_le_center hG hi hν I I' hζ n hn sc hs α hα)
    (factorCenter_map hG hi hν I I' hζ n hn sc α hα) mq₀ mqα he B.representation).mpr hq

set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "fα" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψα)
set_option hygiene false in
local notation "parα" => rationalUnramifiedParameterHomeomorph (Eα).symm

include hs in
/-- The generic comparison data of `genericComparisonDataOfSquareIntegrable` for the twists of
the conjugate `ⁿB` on the Levi of `ψ_α`, between the parabolics of `θ_s` and of `ψ_α`, for the
carried center and measure. -/
def factorGenericData (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) :
    ActualCommonLeviV3.GenericComparisonData ψα hG K hK θs hθψ fθ ψα rfl fα
      (conjugateRep hG hi hν I I' hζ n hn α hα B) :=
  letI := factorCenterMeasure_invInvariant hG hi hν I I' hζ n hn sc hs α hα mq₀
  ActualCommonLeviV3.genericComparisonDataOfSquareIntegrable ψα hG
    (conjugateRep hG hi hν I I' hζ n hn α hα B) Cα
    (factorCenter_le_center hG hi hν I I' hζ n hn sc hs α hα) mqα K hK θs hθψ fθ ψα rfl fα
    (factorCenter_isSquareIntegrable hG hi hν I I' hζ n hn sc hs α hα mq₀ B hq)
    ((isIrreducible_comp_continuousMulEquiv_iff B.representation (eα)).mpr hiB)
    (factorCenter_isActual hG hi hν I I' hζ n hn sc hs α hα)

end FactorCenter

end Langlands.HarishChandraSchwartz.WeakExpansion
