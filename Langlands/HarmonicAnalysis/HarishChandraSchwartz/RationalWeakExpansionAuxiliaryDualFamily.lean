import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryPositivePairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryContinuation
import Langlands.Representation.Plancherel.CompactPictureNondegeneracy

/-! # The dual identity of the auxiliary test vectors in a fixed family

The two pairings for the auxiliary dual vector `ǔ` at `z` give an identity in any dual family
`(u, c, b)` for the average over `Q ∩ K`. The family depends on the compact pictures and the
averaging map, which are fixed across parameters. For every compact-picture section `v`,
`γ⁻¹ ∑ⱼ ⟨F₊(z) uⱼ, δ t⟩_{K'} ⟨F₊(z) v, δ (F₋(z⁻¹) bⱼ)⟩_{K'} = ⟨F₊(z) v, δ t⟩_{K'}`. -/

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


local instance auxiliaryFamilyAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryFamilyLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryFamilyLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryFamilyLeviFiniteType (J : Set (characterLattice T)) :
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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "a₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "a₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "c₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ' a₊
set_option hygiene false in
local notation "c₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') a₋
set_option hygiene false in
local notation "A₊(" B ")" => conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B
set_option hygiene false in
local notation "Č₊[" B "]" => (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).contragredient
set_option hygiene false in
local notation "Č₋[" B "]" => conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ (B).contragredient
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'

local instance auxiliaryFamilyPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₊" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊)
set_option hygiene false in
local notation "Lc₊" => cFactorCompactTranslation hG hi hν I I' hζ n hn ζ' a₊ K hK hPK
set_option hygiene false in
local notation "Lc₋" => cFactorCompactTranslation hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK


variable (B : SmoothRep.{0, u, uV} ℂ 𝐌) (z : unramifiedCharacters ν₀)
  (Q : OpenSubgroup (rationalPoints G))

section Lower

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "L" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "ιG₊" => lowerPointHom I' ζ' a₊
set_option hygiene false in
local notation "θ₊" => CommGroupScheme.groupHom ζ' ≫ i

variable (K' : OpenSubgroup (rationalPoints L)) (hK' : IsCompact (K' : Set (rationalPoints L)))
  (hPK' : ∀ g : rationalPoints L, ∃ p : DynamicOppositeStandardIntertwining.parabolic χs,
    ∃ k : K', g = (p : rationalPoints L) * (k : rationalPoints L))
  (hCST : CentralSplitTorusCharacterStatement.{u})

set_option hygiene false in
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK hCST B K' hK' hPK'
set_option hygiene false in
local notation "Q'" => lowerTestSubgroup K' ιG₊ Q.toSubgroup

set_option hygiene false in
local notation "νS" => ((pairQuotientMeasure K hK ψ₊ ψ₋
  (sourceTestOrbit (radical ψ₊) (radical ψ₋) Q)).toReal : ℂ)
set_option hygiene false in
local notation "γK" => ((RationalDynamicSource.gammaReal θ₊ K hK : ℝ) : ℂ)
set_option hygiene false in
local notation "μQ" => ((CompactInduction.measure K hK (compactTestSupport
  (DynamicOppositeStandardIntertwining.parabolic ψ₊) K
  (Q.toSubgroup.subgroupOf K.toSubgroup))).toReal : ℂ)
set_option hygiene false in
local notation "μQ'" => ((CompactInduction.measure K' hK' (compactTestSupport
  (DynamicOppositeStandardIntertwining.parabolic χs) K' Q')).toReal : ℂ)


set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv
  (DynamicOppositeStandardIntertwining.decomposition χs) K'
  (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm)

variable (hδ₁ : SquaredModulusCompatibility
    (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
    (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
  (h₁ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B])
  (hQ : IsCompact (Q : Set (rationalPoints G)))
  (x : Č₊[B]) (hx : x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup)

set_option hygiene false in
local notation "ǔ" => auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx

set_option hygiene false in
local notation "dS" => DynamicOppositeStandardIntertwining.decomposition χs
set_option hygiene false in
local notation "BS" => SmoothRep.pullback (eₛ).symm B
set_option hygiene false in
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK hCST
  B.contragredient K' hK' hPK'

include hG hi hν hζ hn hζ' hδ₁ h₁ hQ hx in
/-- **The dual identity in a fixed family.** Let `u₁, …, u_r` be compact-picture sections,
`c₁, …, c_r` linear forms and `b₁, …, b_r` sections of the contragredient such that the
average over `Q ∩ K` of every section `s` is `∑ⱼ cⱼ(s) uⱼ` and `⟨s, bⱼ⟩_K = cⱼ(s)`. Under the
hypotheses of `compactPictureDualPairing_auxiliaryDualVector_lower` and
`compactPictureDualPairing_negativeFactor_auxiliaryDualVector`, for every compact-picture
section `v` of `Ind_P^G(B)`:
`γ⁻¹ ∑ⱼ ⟨F₊ uⱼ, δ t⟩_{K'} ⟨F₊ v, δ (F₋(z⁻¹) bⱼ)⟩_{K'} = ⟨F₊ v, δ t⟩_{K'}`. -/
theorem sum_negativeFactor_dualFamily
    (hnK : (n : rationalPoints G) ∈ K) (hQK : Q ≤ K)
    [Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B)]
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (hD' : z⁻¹ ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient)
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (hz : par₊ z ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B))
    (h₀ : (par₊ z)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B])
    (hA : (twistObject ψ₊ (par₊ z) A₊(B)).IsAdmissible)
    (hi₀ : ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
      (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ z) A₊(B))).IsIrreducible)
    (hi₁ : ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ z) A₊(B))).IsIrreducible)
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hKs : CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋)
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (hKP : ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊)
    (t : CompactInductionPicture dS K' (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : Q', Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      Q' → Induction.eval _ _ t k = 0)
    {r : ℕ} (u : Fin r → CompactInductionPicture dM K B)
    (c : Fin r → CompactInductionPicture dM K B →ₗ[ℂ] ℂ)
    (b : Fin r → CompactInductionPicture dM K B.contragredient)
    (he : ∀ s, compactFixedAverage dM K hK Q B s = ∑ j, c j s • u j)
    (hb : ∀ j s, compactPictureDualPairing dM K hK B s (b j) = c j s)
    (v : CompactInductionPicture dM K B) :
    γK⁻¹ * ∑ j, compactPictureDualPairing dS K' hK' BS (F₊ ⟨z, hD⟩ (u j)) (δ t) *
        compactPictureDualPairing dS K' hK' BS (F₊ ⟨z, hD⟩ v) (δ (F₋ ⟨z⁻¹, hD'⟩ (b j))) =
      compactPictureDualPairing dS K' hK' BS (F₊ ⟨z, hD⟩ v) (δ t) := by
  have hm : Continuous (dM).projection :=
    continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
  have hfix : ǔ ∈ CompactFixedVectors dM K B.contragredient Q := fun q =>
    Subtype.ext (Subtype.ext (funext fun k =>
      auxiliaryDualVector_eval_mul hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx hnK q
        k))
  have hQo' : IsOpen ((Q.toSubgroup.subgroupOf K.toSubgroup : Subgroup K) : Set K) :=
    Q.isOpen.preimage continuous_subtype_val
  have hQo'' : IsOpen ((Q' : Subgroup K') : Set K') :=
    isOpen_lowerTestSubgroup K' ιG₊ (continuous_lowerPointHom I' ζ' a₊) Q.isOpen
  let Lt : CompactInductionPicture dM K B →ₗ[ℂ] ℂ :=
    (compactPictureDualBilin dS K' hK' BS).flip (δ t) ∘ₗ F₊ ⟨z, hD⟩
  let Φ : CompactInductionPicture dM K B.contragredient →ₗ[ℂ] ℂ :=
    compactPictureDualBilin dS K' hK' BS (F₊ ⟨z, hD⟩ v) ∘ₗ
      (δ).toLinearEquiv.toLinearMap ∘ₗ F₋ ⟨z⁻¹, hD'⟩
  exact sum_dualIdentity_of_projection_pairing (compactPictureDualBilin dM K hK B) u c b
    (compactFixedAverage dM K hK Q B) Lt
    (fun y hy => compactPicture_eq_zero_of_pairing_right dM K hK hm B y hy) he hb μQ μQ' γK
    (compactTestSupport_measure_ne_zero K hK _ hQo')
    (compactTestSupport_measure_ne_zero K' hK' _ hQo'') ǔ
    (fun s => (compactPictureDualPairing_compactFixedAverage_left dM K hK Q B s ǔ hfix).symm)
    (fun s => compactPictureDualPairing_auxiliaryDualVector_lower hG hi hν I I' hζ n hn hζ' K hK
      hPK B z Q K' hK' hPK' hCST hδ₁ h₁ hQ x hx hnK hQK hKL hD hδ hδ₀ hz h₀ hA hi₀ hi₁
      (compactFixedAverage dM K hK Q B s)
      (fun q k => congrArg (fun f => Induction.eval _ _ f k)
        (compactFixedAverage_mem dM K hK Q B s q)) t ht ht0)
    Φ v
    (compactPictureDualPairing_negativeFactor_auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK
      hPK B z Q K' hK' hPK' hCST hδ₁ h₁ hQ x hx hK₁₀ hK₂₁ hKs hQK hD hD' h₂₀ hQo hKL hQK' hKP t
      ht ht0 v)

end Lower

end Langlands.HarishChandraSchwartz.WeakExpansion
