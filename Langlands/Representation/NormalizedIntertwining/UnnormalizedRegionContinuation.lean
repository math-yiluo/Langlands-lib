import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank

/-!
# Rational presentations from an arbitrary region of convergence

The rational continuation of the standard compact intertwining operators and the resulting
rational presentation of the unnormalized intertwining operators only use, on an open set `Ω` of
unramified characters of the block Levi subgroup, full convergence of the integrals and local
integrable domination of the compact-picture integrands. This module carries out the
construction for such an `Ω`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General Jacquet
open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining Langlands.GroupScheme
open Langlands.Plancherel.UnramifiedOperatorFamily
open Langlands.AlgebraicGeometry.PointTopology

universe uF uV

section Region

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance regFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance regFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance regFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance regFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance regFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance regGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance regGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

local instance regLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance regLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance regLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

local instance regLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local instance regTargetMeasurable : MeasurableSpace (targetRadical F B σ) := borel _
local instance regTargetBorel : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
local instance regIntersectionMeasurable :
    MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
local instance regIntersectionBorel :
    BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
local instance regQuotientMeasurable : MeasurableSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
local instance regQuotientBorel : BorelSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : MeasureTheory.Measure F.Carrier)
  [MeasureTheory.Measure.IsAddHaarMeasure μF]
  (μU' : MeasureTheory.Measure (targetRadical F B σ))
  (μI : MeasureTheory.Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
  [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible _ μU' μI
    (inversionMeasure F.canonicalTopologicalData B μF σ))
  (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))

omit [BorelSpace F.Carrier] [μF.IsAddHaarMeasure] in
include hqν in
/-- Full scalar convergence of a twist of an admissible representation gives full convergence. -/
theorem domain_twist_eq_top_of_scalarDomain (hadm : A.IsAdmissible)
    {χ : unramifiedCharacters (leviNorms F B)}
    (h : StandardIntertwining.scalarDomain B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤) :
    domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (targetRadical F B σ)
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤ := by
  have hadm' : (A.twist χ.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNorms F B) χ)).IsAdmissible :=
    (isAdmissible_twist_iff _ _ (unramifiedCharacter_isOpen_ker (leviNorms F B) χ)).mpr hadm
  rw [← scalarDomain_eq_domain (h := B.generalSemidirectDecomposition)
    (hU := B.isClosed_unipotentSubgroup F.Carrier) (U' := targetRadical F B σ)
    (ν := inversionMeasure F.canonicalTopologicalData B μF σ)
    (h' := targetDecomposition F B σ) (hU' := isClosed_targetRadical F B σ)
    (μU' := μU') (μI := μI) (hν := hqν) (hM := B.isClosed_leviSubgroup F.Carrier)
    (hA := hadm') (hsq := squaredModulusCompatibility F B σ)]
  exact h

variable (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
  (Ω : Set (unramifiedCharacters (leviNorms F B)))
  (hfull : ∀ χ ∈ Ω, domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetRadical F B σ)
    (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
    (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤)

omit [BorelSpace F.Carrier] [μF.IsAddHaarMeasure] in
include hadm hfin in
/-- **Rationality on a region.** If `Ω` is open, the twists by its characters have full domain
and the compact-picture integrands are locally dominated on `Ω`, then the standard compact
operators form a rational family on `Ω`. -/
theorem isRationalOperatorOn_region (hΩ : IsOpen Ω)
    (hdom : CompactIntegralLocallyDominatedOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
      (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
      (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
      (targetRadical F B σ) (inversionMeasure F.canonicalTopologicalData B μF σ) Ω) :
    IsRationalOperatorOn Ω (fun χ : Ω =>
      unnormalizedCompactOperator F B σ μF μU' μI hqν A χ.val (hfull χ.val χ.2)) := by
  have hfull' : ∀ χ : Ω,
      domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
        (targetRadical F B σ)
        (A.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ.val))
        (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤ :=
    fun χ => hfull χ.val χ.2
  have : LocallyCompactSpace (targetRadical F B σ) :=
    (isClosed_targetRadical F B σ).locallyCompactSpace
  obtain ⟨b, hb, hpoly⟩ := exists_uniform_standardCompactOperator_numerator
    (h := B.generalSemidirectDecomposition) (hU := B.isClosed_unipotentSubgroup F.Carrier)
    (hδ := sourceRadical_isUnimodular F B) (K := compactOpen F (m + 1))
    (hP := B.isClosed_parabolic F.Carrier) (hK := isCompact_compactOpen F (m + 1))
    (hPK := exists_parabolic_mul_compactOpen F B) (ν := leviNorms F B)
    (hν := continuous_leviNorms F B) (hr := continuous_sourceProjection F B) (A := A)
    (h' := targetDecomposition F B σ) (hU' := isClosed_targetRadical F B σ)
    (hδ' := targetRadical_isUnimodular F B σ) (hP' := isClosed_targetParabolic F B σ)
    (hP'K := exists_targetParabolic_mul_compactOpen F B σ)
    (hr' := continuous_targetProjection F B σ)
    (qν := inversionMeasure F.canonicalTopologicalData B μF σ) (μU' := μU') (μI := μI)
    (hqν := hqν) (hM := B.isClosed_leviSubgroup F.Carrier)
    (hsq := squaredModulusCompatibility F B σ)
    (hMUbar := B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F.Carrier)
    (hPUbar := fun x hxP hxU =>
      B.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic _ hxU hxP)
    (g := B.blockScalar F.Carrier (contractingScalar F B))
    (hbasis := sourceRadical_hasOppositeIwahoriContractionBasis F B)
    (htarget := targetRadical_hasOppositeIwahoriContractionBasis F B σ)
    (hadm := hadm) (hfin := hfin) (Ω := Ω) (hfull := hfull')
  have : FirstCountableTopology (unramifiedCharacters (leviNorms F B)) :=
    firstCountableTopology_transportedRationalUnramifiedCharacters (leviScheme F B)
    (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
    (leviPointEquiv F B)
  exact transported_isRationalOperatorOn_of_weak_continuity (leviScheme F B)
    (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
    rationalUnramifiedLocalHypersurfaceDivisibility (leviPointEquiv F B)
    (compactPictureScalarTests (targetDecomposition F B σ) (compactOpen F (m + 1)) A)
    (compactPictureScalarTests_separates (targetDecomposition F B σ) (compactOpen F (m + 1)) A
      (B.isClosed_leviSubgroup F.Carrier))
    hΩ b hb _
    (standardCompactOperator_isWeaklyContinuousOn_of_dominated B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
      (exists_parabolic_mul_compactOpen F B) (leviNorms F B) (continuous_leviNorms F B)
      (continuous_sourceProjection F B) A (targetRadical F B σ)
      (inversionMeasure F.canonicalTopologicalData B μF σ) (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
      (isClosed_targetParabolic F B σ) (exists_targetParabolic_mul_compactOpen F B σ)
      (continuous_targetProjection F B σ) μU' μI hqν (B.isClosed_leviSubgroup F.Carrier)
      (squaredModulusCompatibility F B σ) Ω hfull' hdom)
    hpoly

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] in
/-- The region `Ω` read on the scheme characters. -/
def schemeRegion : Set (unramifiedCharacters (schemeNorms F B)) :=
  schemeCharacterEquiv F B ⁻¹' Ω

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] in
theorem isOpen_schemeRegion (hΩ : IsOpen Ω) : IsOpen (schemeRegion F B Ω) :=
  hΩ.preimage (schemeCharacterEquiv F B).continuous

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] in
theorem nonempty_schemeRegion (hne : Ω.Nonempty) : (schemeRegion F B Ω).Nonempty :=
  hne.preimage (schemeCharacterEquiv F B).surjective

/-- The standard intertwining integrals at the scheme characters of `Ω`, as intertwining maps
between the source and target inductions. -/
def regionIntertwiner (χ : schemeRegion F B Ω) :
    (UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ.val) A).representation.IntertwiningMap
    (UnramifiedLeviInduction (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ.val) A).representation :=
  fullSourceIntertwiner B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ) _
    (inversionMeasure F.canonicalTopologicalData B μF σ) μU' μI hqν
    (B.isClosed_leviSubgroup F.Carrier) (squaredModulusCompatibility F B σ)
    (hfull (schemeCharacterEquiv F B χ.val) χ.2)

variable (hΩ : IsOpen Ω)
  (hdom : CompactIntegralLocallyDominatedOn B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
    (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
    (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
    (targetRadical F B σ) (inversionMeasure F.canonicalTopologicalData B μF σ) Ω)
  (hne : Ω.Nonempty)

omit [BorelSpace F.Carrier] [μF.IsAddHaarMeasure] in
include hadm hfin hΩ hdom in
/-- The standard intertwiners are rational on the scheme region. -/
theorem regionIntertwiner_rational :
    IsRationalOperatorOn (schemeRegion F B Ω) (fun χ =>
      compactIntertwiningOperator B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
        (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
        (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
        (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
        (continuous_sourceProjection F B) (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (isClosed_targetParabolic F B σ) (exists_targetParabolic_mul_compactOpen F B σ)
        (continuous_targetProjection F B σ) (schemeCharacterEquiv F B χ.val) A
        (regionIntertwiner F B σ μF μU' μI hqν A Ω hfull χ)) :=
  (isRationalOperatorOn_transport_iff (leviPointEquiv F B) (schemeNorms F B) Ω (fun χ =>
      unnormalizedCompactOperator F B σ μF μU' μI hqν A χ.val (hfull χ.val χ.2))).mpr
    (isRationalOperatorOn_region F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom)

/-- The continuation data of the standard intertwiners from the scheme region. -/
def regionContinuationData :=
  compactInductionContinuationData (leviScheme F B) (continuous_leviValuationImageProjection F B)
    (leviScheme_isConnectedReductive F B) B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (targetRadical_isUnimodular F B σ) (compactOpen F (m + 1)) (isCompact_compactOpen F (m + 1))
    (B.isClosed_parabolic F.Carrier) (isClosed_targetParabolic F B σ)
    (exists_parabolic_mul_compactOpen F B) (exists_targetParabolic_mul_compactOpen F B σ)
    (continuous_sourceProjection F B) (continuous_targetProjection F B σ) (leviPointEquiv F B)
    (continuous_schemeNorms F B) A (regionIntertwiner F B σ μF μU' μI hqν A Ω hfull)
    (isOpen_schemeRegion F B Ω hΩ) (nonempty_schemeRegion F B Ω hne) subset_rfl
    (regionIntertwiner_rational F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom)

/-- The global numerator at every scheme character, an intertwining map of the compact
pictures. -/
def regionNumeratorCompact (χ : unramifiedCharacters (schemeNorms F B)) :
    (schemeSourceCompactRep F B A χ).IntertwiningMap (schemeTargetCompactRep F B σ A χ) where
  toLinearMap :=
    (regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).numerator χ
  isIntertwining' g :=
    rationalOperatorContinuation_numerator_commutes (leviScheme F B)
      (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
      (isOpen_schemeRegion F B Ω hΩ) (nonempty_schemeRegion F B Ω hne) subset_rfl _
      (regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne)
      (fun ψ => schemeSourceCompactRep F B A ψ g) (fun ψ => schemeTargetCompactRep F B σ A ψ g)
      (unramifiedCompactRepresentation_transport_polynomial B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
        (exists_parabolic_mul_compactOpen F B) (leviPointEquiv F B) (schemeNorms F B)
        (continuous_schemeNorms F B) (continuous_sourceProjection F B) A g)
      (unramifiedCompactRepresentation_transport_polynomial (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (compactOpen F (m + 1)) (isClosed_targetParabolic F B σ) (isCompact_compactOpen F (m + 1))
        (exists_targetParabolic_mul_compactOpen F B σ) (leviPointEquiv F B) (schemeNorms F B)
        (continuous_schemeNorms F B) (continuous_targetProjection F B σ) A g)
      (fun ψ => (compactInductionIntertwinerFamily (leviScheme F B)
        B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
        (sourceRadical_isUnimodular F B) (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (compactOpen F (m + 1)) (isCompact_compactOpen F (m + 1))
        (B.isClosed_parabolic F.Carrier) (isClosed_targetParabolic F B σ)
        (exists_parabolic_mul_compactOpen F B) (exists_targetParabolic_mul_compactOpen F B σ)
        (continuous_sourceProjection F B) (continuous_targetProjection F B σ) (leviPointEquiv F B)
        (continuous_schemeNorms F B) A
        (regionIntertwiner F B σ μF μU' μI hqν A Ω hfull) ψ).isIntertwining' g) χ

/-- **The continued numerator.** At every scheme character, the global polynomial numerator is
an intertwining map between the actual source and target inductions. -/
def regionNumerator (χ : unramifiedCharacters (schemeNorms F B)) :
    (UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A).representation.IntertwiningMap
    (UnramifiedLeviInduction (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A).representation :=
  (schemeCompactEquiv F B σ A χ).symm
    (regionNumeratorCompact F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ)

omit [BorelSpace F.Carrier] [MeasureTheory.Measure.IsAddHaarMeasure μF] in
/-- The compact picture of the continued numerator is the global polynomial numerator. -/
theorem regionNumerator_compact (χ : unramifiedCharacters (schemeNorms F B)) :
    (schemeCompactEquiv F B σ A χ
      (regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ)).toLinearMap =
      (regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).numerator χ := by
  exact congrArg Representation.IntertwiningMap.toLinearMap
    (LinearEquiv.apply_symm_apply (schemeCompactEquiv F B σ A χ)
      (regionNumeratorCompact F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ))

omit [BorelSpace F.Carrier] [MeasureTheory.Measure.IsAddHaarMeasure μF] in
/-- Applying the global polynomial numerator to a restricted source section gives the
restriction of the actual numerator applied to that section. -/
theorem regionNumerator_restriction (χ : unramifiedCharacters (schemeNorms F B))
    (f : UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A) :
    (regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).numerator χ
      (schemeSourceRestriction F B A χ f) =
    schemeTargetRestriction F B σ A χ
      (regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ f) := by
  refine (congrArg (fun (L : CompactInductionPicture B.generalSemidirectDecomposition
    (compactOpen F (m + 1)) A →ₗ[ℂ] CompactInductionPicture (targetDecomposition F B σ)
      (compactOpen F (m + 1)) A) => L (schemeSourceRestriction F B A χ f))
    (regionNumerator_compact F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ)).symm.trans ?_
  exact congrArg
    (fun g => schemeTargetRestriction F B σ A χ
      (regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ g))
    (LinearEquiv.symm_apply_apply (schemeSourceRestriction F B A χ) f)

omit [BorelSpace F.Carrier] [MeasureTheory.Measure.IsAddHaarMeasure μF] in
/-- On the region the continued numerator is the denominator times the standard intertwining
integral. -/
theorem regionNumerator_eq_smul (χ : schemeRegion F B Ω) :
    regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ.val =
      (regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).denominator.val
          χ.val •
        regionIntertwiner F B σ μF μU' μI hqν A Ω hfull χ := by
  apply (schemeCompactEquiv F B σ A χ.val).injective
  have hs := LinearEquiv.map_smul (schemeCompactEquiv F B σ A χ.val)
    ((regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).denominator.val
      χ.val)
    (regionIntertwiner F B σ μF μU' μI hqν A Ω hfull χ)
  refine Eq.trans ?_ hs.symm
  apply Representation.IntertwiningMap.ext
  exact (regionNumerator_compact F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne χ.val).trans
    ((regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne).clears χ)

end Region

/-! ### The rational presentation -/

section Presentation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance presFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance presFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance presFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance presFieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance presFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance presGLLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance presGLNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local instance presLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance presLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance presLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance
local instance presLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local notation "A" => embeddedInducing T B π 0

theorem schemeParameterMap_mem_schemeRegion {Ω : Set (unramifiedCharacters (leviNorms F B))}
    {s : Fin B.length → ℂ} (hs : parameterMap F B (parameterPoint T s) ∈ Ω) :
    schemeParameterMap F B (parameterPoint T s) ∈ schemeRegion F B Ω := by
  change schemeCharacterEquiv F B (schemeParameterMap F B (parameterPoint T s)) ∈ Ω
  rw [schemeCharacterEquiv_schemeParameterMap]
  exact hs

local instance presTargetMeasurable : MeasurableSpace (targetRadical F B σ) := borel _
local instance presTargetBorel : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
local instance presIntersectionMeasurable :
    MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
local instance presIntersectionBorel :
    BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
local instance presQuotientMeasurable :
    MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) :=
  borel _
local instance presQuotientBorel :
    BorelSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

set_option maxHeartbeats 2000000 in
/-- **A rational presentation regular on a region.** Let `Ω` be an open set of unramified
characters of the block Levi containing some `χ_s`, on which every twist of `π_1 ⊗ ⋯ ⊗ π_m` has
full scalar domain and the compact-picture integrands are locally dominated. Then there is a
rational family that is regular at every `s` with `χ_s ∈ Ω` and whose value there is the
convergent intertwining integral. -/
theorem exists_presentation_of_region [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier) [μF.IsAddHaarMeasure]
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (Ω : Set (unramifiedCharacters (leviNorms F B))) (hΩ : IsOpen Ω)
    (hne : ∃ s, parameterMap F B (parameterPoint T s) ∈ Ω)
    (hscalar : ∀ χ ∈ Ω, StandardIntertwining.scalarDomain B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      ((A).twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure T B μF σ) = ⊤)
    (hdom : CompactIntegralLocallyDominatedOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
      (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
      (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
      (targetRadical F B σ) (inversionMeasure T B μF σ) Ω) :
    ∃ P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ),
      ∀ s : Fin B.length → ℂ, parameterMap F B (parameterPoint T s) ∈ Ω →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μF σ π s (P.value s) := by
  obtain ⟨μU', μI, hUhaar, hUreg, hUinv, hIhaar, hIreg, hIinv, hqν⟩ :=
    exists_isCompatible_inversionMeasure F B σ μF
  have : IsHaarMeasure μU' := hUhaar
  have : μU'.Regular := hUreg
  have : IsMulRightInvariant μU' := hUinv
  have : IsHaarMeasure μI := hIhaar
  have : μI.Regular := hIreg
  have : IsMulRightInvariant μI := hIinv
  have hadm : (A).IsAdmissible := embeddedInducing_zero_isAdmissible hπ
  have hfin : (A).HasFiniteLength := embeddedInducing_zero_hasFiniteLength hπ
  have hfull : ∀ χ ∈ Ω, domain B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      ((A).twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure T B μF σ) = ⊤ := fun χ hχ =>
    domain_twist_eq_top_of_scalarDomain F B σ μF μU' μI hqν A hadm (hscalar χ hχ)
  have hne' : Ω.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨_, hs⟩
  let pd := regionContinuationData F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne'
  obtain ⟨L, hL⟩ := exists_sourceChartRetraction F B π
  let den := regularPullback (schemeNorms F B) (parameterNorms T (Fin B.length))
    (schemeBlockDeterminants F B) (schemeBlockDeterminants_mem_commonNormKernel F B) pd.denominator
  let χs := fun s : Fin B.length → ℂ => schemeParameterMap F B (parameterPoint T s)
  have hden : ∃ s, regularEval T den s ≠ 0 := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, pd.denominator_nonzero ⟨χs s, schemeParameterMap_mem_schemeRegion F B hs⟩⟩
  let Q : ParameterCharacter T (Fin B.length) → CompactChart T B π →ₗ[ℂ]
      CompactChart T (permutedShape B σ) (permutedBlocks σ π) := fun χ =>
    (targetChartMap F B σ π).comp ((pd.numerator (schemeParameterMap F B χ)).comp L)
  have hQ : IsPolynomialOperatorOn Set.univ (fun χ => Q χ.val) :=
    IsPolynomialOperatorOn.pullback (fun χ _ => Set.mem_univ _)
      ((pd.polynomial.precomp L).postcomp (targetChartMap F B σ π))
  let num := fun s : Fin B.length → ℂ => alignSchemeIntertwiner F B σ π s
    (regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne' (χs s))
  have hchart (s : Fin B.length → ℂ) (f : induced T B π s) :
      compactRestriction (num s f) = Q (parameterPoint T s) (compactRestriction f) := by
    let f₀ := schemeSourceBridge F B π s f
    let J := regionNumerator F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne' (χs s)
    let S := schemeSourceRestriction F B A (χs s)
    have hsource : L (compactRestriction f) = S f₀ :=
      (congrArg L (sourceChartInclusion_restriction F B π s f)).symm.trans (hL (S f₀))
    calc
      compactRestriction (num s f) =
          targetChartMap F B σ π (schemeTargetRestriction F B σ A (χs s) (J f₀)) :=
        (targetChartMap_restriction F B σ π s (J f₀)).symm
      _ = targetChartMap F B σ π (pd.numerator (χs s) (S f₀)) :=
        congrArg (targetChartMap F B σ π)
          (regionNumerator_restriction F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne'
            (χs s) f₀).symm
      _ = Q (parameterPoint T s) (compactRestriction f) :=
        congrArg (fun x => targetChartMap F B σ π (pd.numerator (χs s) x)) hsource.symm
  let P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ) :=
    ⟨den, hden, Q, hQ, num, hchart⟩
  refine ⟨P, fun s hs => ?_⟩
  let χ : schemeRegion F B Ω := ⟨χs s, schemeParameterMap_mem_schemeRegion F B hs⟩
  have hb : P.IsRegularAt s := pd.denominator_nonzero χ
  refine ⟨hb, ?_⟩
  let transport := alignSchemeIntertwiner F B σ π s
  let J := regionIntertwiner F B σ μF μU' μI hqν A Ω hfull χ
  have hnum : num s = pd.denominator.val χ.val • transport J :=
    (congrArg transport
      (regionNumerator_eq_smul F B σ μF μU' μI hqν A hadm hfin Ω hfull hΩ hdom hne' χ)).trans
      (map_smul transport _ J)
  have hvalue : P.value s = transport J := by
    change (pd.denominator.val χ.val)⁻¹ • num s = transport J
    rw [hnum, smul_smul, inv_mul_cancel₀ (pd.denominator_nonzero χ), one_smul]
  rw [hvalue]
  apply isIntertwiningIntegral_alignSchemeIntertwiner F B σ π s μF J
  intro f
  exact fullSourceIntertwiner_spec B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) _
    (inversionMeasure T B μF σ) μU' μI hqν (B.isClosed_leviSubgroup F.Carrier)
    (squaredModulusCompatibility F B σ) (hfull (schemeCharacterEquiv F B χ.val) χ.2) f

end Presentation

end Langlands.NormalizedIntertwining.Unnormalized
