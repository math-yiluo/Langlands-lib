import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryDualImage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryTestMass

/-! # The positive auxiliary factor against a lower test section

For a compact-picture section `s` of `Ind_P^G(B)` that is right invariant under `Q ∩ K`, the
positive auxiliary factor `F₊` on fixed compact pictures maps `s` to a lower section that is
right invariant under the lower test subgroup `Q'` of `Q`, with value at `1` the value at `1`
of the compact standard integral `J_{P_s|s·P}` of the compact translation of `s`. Its pairing
with a lower test section on `Q'` is therefore the mass of the lower test support times the
value of the test functional. The module also identifies the lower test support with the
preimage of `K ∩ P(ψ₊) Q` in `K'`. -/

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

local instance auxiliaryPositiveAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryPositiveLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryPositiveLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryPositiveLeviFiniteType (J : Set (characterLattice T)) :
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

local instance auxiliaryPositivePointTopology : TopologicalSpace (rationalPoints M₀) :=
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

include hG hi hν hζ hn hζ' in
/-- **Right invariance of the positive factor.** For `n ∈ K` and `ι_G(K') ⊆ K`, the positive
factor maps a section that is right invariant under `Q ∩ K` to a lower section that is right
invariant under the lower test subgroup `Q'`. -/
theorem cFactorOnCompact_eval_mul_lowerTest (hnK : (n : rationalPoints G) ∈ K)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (s : CompactInductionPicture dM K B)
    (hs : ∀ (q : Q.toSubgroup.subgroupOf K.toSubgroup) (k : K),
      Induction.eval _ _ s (k * q) = Induction.eval _ _ s k)
    (q : Q') (k : K') :
    Induction.eval _ _ (F₊ ⟨z, hD⟩ s) (k * q) = Induction.eval _ _ (F₊ ⟨z, hD⟩ s) k := by
  rw [cFactorOnCompact_eq, LinearMap.comp_apply, LinearMap.comp_apply]
  exact cFactorCompactRestriction_mul_lowerTest hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B K' hK'
    hPK' hKL z _ (Q := Q.toSubgroup)
    (fun k q hq => ActualCommonLeviV3.compactFamily_eval_mul_of_eval_mul ψ₊ A₊(B) K θs c₊.symm
      ψ₊ rfl hG hK fθ f₊ _ _ (Q.toSubgroup.subgroupOf K.toSubgroup) (Lc₊ B z s)
      (cFactorCompactTranslation_eval_mul hG hi hν I I' hζ n hn hζ' K hK hPK B hnK z _ s hs)
      ⟨q, Subgroup.mem_subgroupOf.mpr hq⟩ k) q k

include hG hi hν hζ hn hζ' in
/-- **The value at `1` of the positive factor.** For `ι_G(K') ⊆ K`, the value at `1` of the
positive factor is the value at `1` of the compact standard integral `J_{P_s|s·P}` of the
compact translation of the section. -/
theorem cFactorOnCompact_eval_one (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hz : par₊ z ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B))
    (s : CompactInductionPicture dM K B) :
    ((F₊ ⟨z, hD⟩ s).1.1 1 : B) =
      ((compactFamily ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ hδ A₊(B)
        ⟨_, hz⟩ (Lc₊ B z s)).1.1 1 : B) := by
  rw [cFactorOnCompact_eq, LinearMap.comp_apply, LinearMap.comp_apply]
  have h := cFactorCompactRestriction_eval_of_mem hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B K' hK'
    hPK' hKL z (compactFamily ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ hδ A₊(B) ⟨_, hz⟩ (Lc₊ B z s)) 1
  have h1 : (⟨ιG₊ ((1 : K') : rationalPoints L), hKL 1⟩ : K) = 1 := by
    apply Subtype.ext
    exact map_one (lowerPointHom I' ζ' a₊)
  rw [h1] at h
  exact h

include hG hi hν hζ hn hζ' in
/-- **The positive factor against a lower test section.** For `n ∈ K`, `ι_G(K') ⊆ K` and a
section `s` right invariant under `Q ∩ K`, the compact pairing at `K'` of `F₊ s` with a lower
section `t'` of the contragredient that equals `x'` on `Q'` and vanishes off `(P(χ_s) ∩ K') Q'`
is `μ_{K'}((P(χ_s) ∩ K') Q') · x'((F₊ s)(1))`. -/
theorem compactPictureDualPairing_cFactorOnCompact_lowerTest (hnK : (n : rationalPoints G) ∈ K)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (s : CompactInductionPicture dM K B)
    (hs : ∀ (q : Q.toSubgroup.subgroupOf K.toSubgroup) (k : K),
      Induction.eval _ _ s (k * q) = Induction.eval _ _ s k)
    (t' : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition χs) K'
      (SmoothRep.pullback (eₛ).symm B).contragredient)
    (x' : SmoothDual (SmoothRep.pullback (eₛ).symm B).representation)
    (ht' : ∀ q : Q', Induction.eval _ _ t' q = x')
    (ht'0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs)
      K' Q' → Induction.eval _ _ t' k = 0) :
    compactPictureDualPairing (DynamicOppositeStandardIntertwining.decomposition χs) K' hK'
        (SmoothRep.pullback (eₛ).symm B) (F₊ ⟨z, hD⟩ s) t' =
      ((CompactInduction.measure K' hK' (compactTestSupport
          (DynamicOppositeStandardIntertwining.parabolic χs) K' Q')).toReal : ℂ) *
        smoothDualPairing (SmoothRep.pullback (eₛ).symm B).representation x'
          (Induction.eval _ _ (F₊ ⟨z, hD⟩ s) 1) :=
  compactPictureDualPairing_eq_of_test (DynamicOppositeStandardIntertwining.decomposition χs) K'
    hK' _ Q' (isOpen_lowerTestSubgroup K' (lowerPointHom I' ζ' a₊)
      (continuous_lowerPointHom I' ζ' a₊) Q.isOpen) _ t' x'
    (fun q k => cFactorOnCompact_eval_mul_lowerTest hG hi hν I I' hζ n hn hζ' K hK hPK B z Q K'
      hK' hPK' hCST hnK hKL hD s hs q k) ht' ht'0

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hζ' in
/-- **The lower test support as a preimage.** For an outer test subgroup `Q`, if `ι_G(K') ⊆ K`
and every point of `Q ∩ M(ζ')` is `ι_G(k)` for some `k ∈ K'`, then the points `k ∈ K'` with
`ι_G(k) ∈ K ∩ P(ψ₊) Q` are exactly those of `(P(χ_s) ∩ K') Q'`. -/
theorem lowerPointHom_preimage_compactCellSet
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g) :
    (ιG₊).comp K'.toSubgroup.subtype ⁻¹' compactCellSet K.toSubgroup
        (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q.toSubgroup =
      compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K' Q' := by
  ext k
  constructor
  · rintro ⟨-, hmul⟩
    obtain ⟨p, hp, -, q, hq, hqM, he⟩ := (hQo.levi_mem_mul_iff hG hi
      (lowerPointHom_mem_levi I' ζ' a₊ (k : rationalPoints L))).mp hmul
    obtain ⟨l, hl⟩ := hQK' q hq hqM
    refine ⟨k * l⁻¹, ?_, l, ?_, by group⟩
    · show ((k * l⁻¹ : K') : rationalPoints L) ∈ DynamicOppositeStandardIntertwining.parabolic χs
      apply mem_lowerParabolic_of_lowerPointHom_mem hG hi hν I I' hζ n hn ζ' a₊
      change ιG₊ ((k : rationalPoints L) * (l : rationalPoints L)⁻¹) ∈ _
      have he' : ιG₊ (k : rationalPoints L) = p * q := he
      rw [map_mul, map_inv, hl, he', mul_inv_cancel_right]
      exact hp
    · refine (mem_lowerTestSubgroup K' ιG₊).mpr ?_
      rw [hl]
      exact hq
  · rintro ⟨p, hp, q, hq, rfl⟩
    refine ⟨hKL (p * q), ιG₊ (p : rationalPoints L),
      lowerPointHom_mem_of_mem_lowerParabolic hG hi hν I I' hζ n hn ζ' a₊ _ hp,
      ιG₊ (q : rationalPoints L), (mem_lowerTestSubgroup K' ιG₊).mp hq, ?_⟩
    change ιG₊ ((p : rationalPoints L) * (q : rationalPoints L)) = _
    exact map_mul _ _ _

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

include hG hi hν hζ hn hζ' in
/-- **The mass of the test support through the lower group.** Let `K` split along
`(ψ₊, ψ₋)`, let `Q ≤ K` be an outer test subgroup, let `ι_G(K') ⊆ K`, let every point of
`Q ∩ M(ζ')` be `ι_G(k)` for some `k ∈ K'`, and let `K ∩ P(ζ') = ι_G(K') (K ∩ U(ζ'))`. Then
`μ_K((P(ψ₊) ∩ K)(Q ∩ K)) = γ⁻¹ · ν(S) · μ_{K'}((P(χ_s) ∩ K') Q')`, where `γ` is `gammaReal` of
`ζ'` at `K` and `ν(S)` is the quotient mass of the test orbit of `Q`. -/
theorem compactTestSupport_measure_eq_lower
    (hKs : CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋) (hQK : Q ≤ K)
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (hKP : ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊) :
    μQ = γK⁻¹ * (νS * μQ') := by
  have hRI := compactInductionMeasure_isMulRightInvariant K' hK'
  have hP1 : IsProbabilityMeasure (CompactInduction.measure K' hK') :=
    CompactInduction.measure_isProbability K' hK'
  let _ : BorelSpace K' := inferInstanceAs (BorelSpace (K' : Subgroup (rationalPoints L)))
  let _ : ContinuousMul K' := inferInstanceAs (ContinuousMul (K' : Subgroup (rationalPoints L)))
  let _ : MeasurableMul K' :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  have h := compactTestSupport_measure_eq hG hi K hK hKs Q hQK hQo
    ((ιG₊).comp K'.toSubgroup.subtype)
    ((continuous_lowerPointHom I' ζ' a₊).comp continuous_subtype_val).measurable
    (CompactInduction.measure K' hK') hKL
    (fun k => Dynamic.centralizer_le_parabolic θ₊ _
      (lowerPointHom_mem_levi I' ζ' a₊ (k : rationalPoints L))) hKP
  rw [lowerPointHom_preimage_compactCellSet hG hi hν I I' hζ n hn hζ' K Q K' hQo hKL hQK'] at h
  exact h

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

include hG hi hν hζ hn hζ' in
/-- **The value of the lower test functional.** The functional of `(B ∘ e_s⁻¹)^∨` obtained from
`x̌` (through `dualConjugateLinearEquiv` and the contragredient-pullback comparison) takes at the
value at `1` of the positive factor the value of `x̌` at the value at `1` of the compact standard
integral of the compact translation. -/
theorem smoothDualPairing_cFactorOnCompact_eval_one
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hz : par₊ z ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B))
    (s : CompactInductionPicture dM K B) :
    smoothDualPairing (SmoothRep.pullback (eₛ).symm B).representation
        (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm (dCLE B x))
        (Induction.eval _ _ (F₊ ⟨z, hD⟩ s) 1) =
      smoothDualPairing (A₊(B)).representation x
        (Induction.eval _ _ (compactFamily ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ hδ A₊(B)
          ⟨_, hz⟩ (Lc₊ B z s)) 1) := by
  have h := cFactorOnCompact_eval_one hG hi hν I I' hζ n hn hζ' K hK hPK B z K' hK' hPK' hCST hKL
    hD hδ hz s
  exact congrArg (smoothDualPairing (A₊(B)).representation x) h

include hG hi hν hζ hn hζ' in
/-- **The auxiliary dual vector against the positive factor.** Let `n ∈ K`, `Q ≤ K` and
`ι_G(K') ⊆ K`. Let `t` be a lower compact-picture section with coefficients in
`(e_s⁻¹)^*(B^∨)` whose value on `Q'` is `dualConjugateLinearEquiv … B x̌` and whose value outside
`(P(χ_s) ∩ K') Q'` is zero. Then for each compact-picture section `s` of `Ind_P^G(B)` right
invariant under `Q ∩ K`,
`μ_{K'}((P(χ_s) ∩ K') Q') · ⟨s, ǔ⟩_K = μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · ⟨F₊ s, δ t⟩_{K'}`,
where `δ` is the equivalence on lower compact-picture sections induced by the coefficient
equivalence from `(e_s⁻¹)^*(B^∨)` to `((e_s⁻¹)^* B)^∨`. -/
theorem compactPictureDualPairing_auxiliaryDualVector_lower
    (hnK : (n : rationalPoints G) ∈ K) (hQK : Q ≤ K)
    [Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B)]
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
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
    (s : CompactInductionPicture dM K B)
    (hs : ∀ (q : Q.toSubgroup.subgroupOf K.toSubgroup) (k : K),
      Induction.eval _ _ s (k * q) = Induction.eval _ _ s k)
    (t : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition χs) K'
      (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : Q', Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      Q' → Induction.eval _ _ t k = 0) :
    μQ' * compactPictureDualPairing dM K hK B s ǔ =
      μQ * compactPictureDualPairing (DynamicOppositeStandardIntertwining.decomposition χs) K'
        hK' (SmoothRep.pullback (eₛ).symm B) (F₊ ⟨z, hD⟩ s) (δ t) := by
  rw [compactPictureDualPairing_auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁
      Q hQ x hx hnK hQK hδ hδ₀ hz h₀ hA hi₀ hi₁ s hs,
    compactPictureDualPairing_cFactorOnCompact_lowerTest hG hi hν I I' hζ n hn hζ' K hK hPK B z Q
      K' hK' hPK' hCST hnK hKL hD s hs (δ t)
      (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm (dCLE B x))
      (fun q => by rw [compactInductionPictureEquiv_eval, ht q])
      (fun k hk => by rw [compactInductionPictureEquiv_eval, ht0 k hk, map_zero]),
    smoothDualPairing_cFactorOnCompact_eval_one hG hi hν I I' hζ n hn hζ' K hK hPK B z K' hK' hPK'
      hCST x hKL hD hδ hz s]
  ring

include hG hi hν hζ hn hζ' in
/-- **The negative factor of the auxiliary dual vector against the positive factor.** Under the
hypotheses of `cFactorOnCompact_auxiliaryDualVector` and `compactTestSupport_measure_eq_lower`,
for every compact-picture section `v` of `Ind_P^G(B)`:
`γ⁻¹ · μ_{K'}((P(χ_s) ∩ K') Q') · ⟨F₊ v, δ (F₋(z⁻¹) ǔ)⟩_{K'} =
μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · ⟨F₊ v, δ t⟩_{K'}`. -/
theorem compactPictureDualPairing_negativeFactor_auxiliaryDualVector
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hKs : CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋) (hQK : Q ≤ K)
    (hD : z ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (hD' : z⁻¹ ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient)
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (hKP : ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊)
    (t : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition χs) K'
      (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : Q', Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      Q' → Induction.eval _ _ t k = 0)
    (v : CompactInductionPicture dM K B) :
    γK⁻¹ * μQ' * compactPictureDualPairing (DynamicOppositeStandardIntertwining.decomposition χs)
        K' hK' (SmoothRep.pullback (eₛ).symm B) (F₊ ⟨z, hD⟩ v)
        (δ (cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK hCST B.contragredient K'
          hK' hPK' ⟨z⁻¹, hD'⟩ ǔ)) =
      μQ * compactPictureDualPairing (DynamicOppositeStandardIntertwining.decomposition χs) K'
        hK' (SmoothRep.pullback (eₛ).symm B) (F₊ ⟨z, hD⟩ v) (δ t) := by
  rw [cFactorOnCompact_auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx
      K' hK' hPK' hCST hK₁₀ hK₂₁ hD' h₂₀ hQo hKL hQK' t ht ht0,
    map_smul, compactPictureDualPairing_smul_right,
    compactTestSupport_measure_eq_lower hG hi hν I I' hζ n hn hζ' K hK Q K' hK' hKs hQK hQo hKL
      hQK' hKP]
  ring

end Lower

end Langlands.HarishChandraSchwartz.WeakExpansion
