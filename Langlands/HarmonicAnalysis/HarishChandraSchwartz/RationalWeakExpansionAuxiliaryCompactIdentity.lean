import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryGoodIdentity

/-! # The dual identity for the integral dual of an averaged test functional

Let `b̌` be a compact-picture section of the contragredient whose pairing with every section `s`
is a constant times the pairing of the continued positive compact factor of the average of `s`
over `Q ∩ K` with a lower test section `t`. Then the pairing of the continued positive factor of
any section `v` with the continued negative factor of `b̌` is the source gamma times the same
constant times the pairing of the continued positive factor of `v` with `t`
(`pairing_continuedFactor_of_goodDomain`). The proof expands `b̌` in a dual family for the average
(`exists_compactFixed_dualFamily`) and applies `sum_continuedFactor_dualFamily_of_goodDomain`. -/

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

local instance auxiliaryCompactIdentityAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryCompactIdentityLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryCompactIdentityLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryCompactIdentityLeviFiniteType (J : Set (characterLattice T)) :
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

local instance auxiliaryCompactIdentityPointTopology : TopologicalSpace (rationalPoints M₀) :=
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

/-! ### The parameters of the auxiliary factors -/

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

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
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm
set_option hygiene false in
local notation "θT" => thetaCharacterTransport hG hi hν I hζ n
set_option hygiene false in
local notation "CD(" B ")" => chainDomain hG hi hν I I' hζ hζ' n hn K hK
  (thetaConjugateRep hG hi hν I hζ n B) (thetaConjugateRep hG hi hν I hζ n (B).contragredient)
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₊" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊)

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

/-! ### An abstract form of the identity -/

section Abstract

variable {S Sd W Wd : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup Sd] [Module ℂ Sd]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Wd] [Module ℂ Wd]

/-- **Abstract dual identity.** Let `pS` and `pW` be bilinear pairings, `Cp`, `Cm` and `e` linear
maps, `pS` nondegenerate in its second argument, and `(u, c, b)` a dual family for `e`
(`e s = ∑ⱼ cⱼ(s) uⱼ` and `pS s bⱼ = cⱼ(s)`). Suppose that
`g ∑ⱼ pW (Cp uⱼ) t · pW (Cp v) (Cm bⱼ) = pW (Cp v) t` for every `v`. If `pS s b̌ = c₀ pW (Cp (e s)) t`
for every `s`, then `g pW (Cp v) (Cm b̌) = c₀ pW (Cp v) t` for every `v`. -/
theorem pairing_eq_of_dualFamily (pS : S →ₗ[ℂ] Sd →ₗ[ℂ] ℂ) (pW : W →ₗ[ℂ] Wd →ₗ[ℂ] ℂ)
    (Cp : S →ₗ[ℂ] W) (Cm : Sd →ₗ[ℂ] Wd) (e : S →ₗ[ℂ] S)
    (hnd : ∀ y : Sd, (∀ s, pS s y = 0) → y = 0)
    {r : ℕ} (u : Fin r → S) (c : Fin r → S →ₗ[ℂ] ℂ) (b : Fin r → Sd)
    (he : ∀ s, e s = ∑ j, c j s • u j) (hb : ∀ j s, pS s (b j) = c j s)
    (g : ℂ) (t : Wd)
    (hid : ∀ v, g * ∑ j, pW (Cp (u j)) t * pW (Cp v) (Cm (b j)) = pW (Cp v) t)
    (c₀ : ℂ) (bv : Sd) (hbv : ∀ s, pS s bv = c₀ * pW (Cp (e s)) t) (v : S) :
    g * pW (Cp v) (Cm bv) = c₀ * pW (Cp v) t := by
  have key : ∀ s, pS s (c₀ • ∑ j, pW (Cp (u j)) t • b j) = c₀ * pW (Cp (e s)) t := by
    intro s
    rw [he s]
    simp only [map_smul, map_sum, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, hb]
    exact congrArg (c₀ * ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hbv' : bv = c₀ • ∑ j, pW (Cp (u j)) t • b j := by
    rw [← sub_eq_zero]
    exact hnd _ fun s => by rw [map_sub, hbv s, key s, sub_self]
  rw [hbv', ← hid v]
  simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Abstract

/-! ### The identity for the continued factors -/

section Identity

variable (Q : OpenSubgroup (rationalPoints G))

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
local notation "Q'" => lowerTestSubgroup K' ιG₊ Q.toSubgroup

set_option hygiene false in
local notation "γK" => ((RationalDynamicSource.gammaReal θ₊ K hK : ℝ) : ℂ)
set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv
  (DynamicOppositeStandardIntertwining.decomposition χs) K'
  (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm)

set_option hygiene false in
local notation "dS" => DynamicOppositeStandardIntertwining.decomposition χs
set_option hygiene false in
local notation "BS" => SmoothRep.pullback (eₛ).symm B
set_option hygiene false in
local notation "f₋" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₋)
set_option hygiene false in
local notation "Pair₊" => ContinuedPair ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ A₊(B)
set_option hygiene false in
local notation "Pair₋" => ContinuedPair ψ₋ hG K hK θs c₋.symm fθ ψ₋ rfl f₋
  (conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ B.contragredient)
set_option hygiene false in
local notation "parH₊" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "parH₋" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

include hG hi hν hζ hn hζ' hCST hs in
/-- **The dual identity for a section given by its pairings.** In the setting of
`sum_continuedFactor_dualFamily_of_goodDomain`, without the dual family: let `b̌` be a
compact-picture section of `Ind_P^G(B^∨)` and `c₀` a constant with
`⟨s, b̌⟩_K = c₀ ⟨C₊ (e s), δ t⟩_{K'}` for every compact-picture section `s` of `Ind_P^G(B)`, where
`e = compactFixedAverage` is the average over `Q ∩ K`. Then for every section `v`,
`γ⁻¹ ⟨C₊ v, δ (C₋ b̌)⟩_{K'} = c₀ ⟨C₊ v, δ t⟩_{K'}`. -/
theorem pairing_continuedFactor_of_goodDomain
    (hiB : B.IsIrreducible) (hB : B.IsAdmissible)
    (hnK : (n : rationalPoints G) ∈ K) (hQK : Q ≤ K)
    [Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B)]
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (hδ₁ : SquaredModulusCompatibility
      (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hKs : CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋)
    (hQ : IsCompact (Q : Set (rationalPoints G)))
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (hKP : ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊)
    (x : Č₊[B])
    (t : CompactInductionPicture dS K' (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : Q', Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      Q' → Induction.eval _ _ t k = 0)
    {D : Set (unramifiedCharacters ν₀)} (hDo : IsOpen D) (hDne : D.Nonempty)
    (hDc : ∀ y ∈ D, θT (Φ y) ∈ CD(B))
    (hDi : ∀ y ∈ D, ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
          (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible ∧
        ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
          (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible)
    (hx : x ∈ fixedVectors ((Č₊[B]).representation.comp
      (commonDecomposition ψ₊ ψ₊ rfl).projection)
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup)
    (pp : Pair₊) (x₀ : unramifiedCharacters ν₀) (hpp : parH₊ x₀ ∈ pp.regularRegion)
    (pm : Pair₋) (hpm : parH₋ x₀⁻¹ ∈ pm.regularRegion)
    (c₀ : ℂ) (bv : CompactInductionPicture dM K B.contragredient)
    (hbv : ∀ s, compactPictureDualPairing dM K hK B s bv =
      c₀ * compactPictureDualPairing dS K' hK' BS
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp K' hK' hPK'
          (compactFixedAverage dM K hK Q B s)) (δ t))
    (v : CompactInductionPicture dM K B) :
    γK⁻¹ * compactPictureDualPairing dS K' hK' BS
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp K' hK' hPK' v)
        (δ (cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK B.contragredient
          pm x₀⁻¹ hpm K' hK' hPK' bv)) =
      c₀ * compactPictureDualPairing dS K' hK' BS
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp K' hK' hPK' v)
        (δ t) := by
  have hm : Continuous (dM).projection :=
    continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
  have := finiteDimensional_compactFixedVectors dM K hK B hB Q hQK
  obtain ⟨r, u, c, b, -, -, he, hb⟩ := exists_compactFixed_dualFamily dM K hK Q
    (isClosed_standardParabolicPoints_rootSet hG hi hν I) hm B
  exact pairing_eq_of_dualFamily (compactPictureDualBilin dM K hK B)
    (compactPictureDualBilin dS K' hK' BS)
    (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp K' hK' hPK')
    ((δ).toLinearEquiv.toLinearMap ∘ₗ
      cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK B.contragredient
        pm x₀⁻¹ hpm K' hK' hPK')
    (compactFixedAverage dM K hK Q B)
    (fun y hy => compactPicture_eq_zero_of_pairing_right dM K hK hm B y hy) u c b he hb γK⁻¹
    (δ t)
    (sum_continuedFactor_dualFamily_of_goodDomain hG hi hν I I' hζ n hn K hK hPK sc hs hζ' B Q
      K' hK' hPK' hCST hiB hB hnK hQK hKL hδ hδ₀ hδ₁ hK₁₀ hK₂₁ hKs hQ hQo hQK' hKP x t ht ht0
      hDo hDne hDc hDi hx u c b he hb pp x₀ hpp pm hpm)
    c₀ bv hbv v

end Identity

end Langlands.HarishChandraSchwartz.WeakExpansion
