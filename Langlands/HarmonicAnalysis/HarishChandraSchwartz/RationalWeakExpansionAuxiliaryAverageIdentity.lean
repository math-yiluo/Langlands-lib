import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryOppositeIdentity
import Langlands.Representation.Jacquet.StandardAverageTestTransfer

/-! # Dual-identity data at one Weyl index from a lower test section

At a unitary twist `z` where the positive and negative continued pairs are regular, take for `σ`
the lower induced representation of `M'(F)`, for `E` the forward component map composed with the
Jacquet projection along `U'(F)`, and for the map on smooth functionals the opposite map
`oppositeDualMap`. Let `t` be a nonzero compact-picture section of the lower induction of the
smooth dual of `π`, `w = lowerTestFunctional z t`, and `Q` an open compact subgroup of `K` and of
`K0`. Each point of `Q` factors as `ū (m u')` with `ū` in the opposite radical, `m ∈ Q ∩ M'(F)`,
`u' ∈ U'(F)` and `m u' ∈ Q`. The modulus of `U'` is trivial on `Q ∩ M'(F)`. If the continued
compact factors satisfy the dual identity for the compact-picture average over `Q`
(the hypothesis of `oppositeDualMap_lowerTest_of_pairing`), then the lower coefficients of every
extension `C` of the c-function satisfy `AverageTestDualIdentity`
(`averageTestDualIdentity_of_lowerTest`). -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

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
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "pL" => parabolic_isClosed χs
set_option hygiene false in
local notation "rL" => projection_continuous χs
set_option hygiene false in
local notation "cL" => DynamicInducedOrbit.leviNormCharacters_continuous χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
set_option hygiene false in
local notation "lrph" => leviRationalPointHomeomorph i ν I'

section AverageIdentity

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)

set_option hygiene false in
local notation "K'" => lowerK hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hK'" => lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hPK'" => lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "CE" => CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "ψ(" a ")" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i a (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁(" a ")" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ(a))
set_option hygiene false in
local notation "Pair₊" => ContinuedPair ψ(ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn ζ' α₊).symm f₀ ψ(ζ') rfl f₁(ζ')
  (conjugateRep hG hi hν I I' hζ n hn ζ' α₊ π.obj)
set_option hygiene false in
local notation "Pair₋" => ContinuedPair ψ(-ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') α₋).symm f₀ ψ(-ζ') rfl f₁(-ζ')
  (conjugateRep hG hi hν I I' hζ n hn (-ζ') α₋ π.obj.contragredient)
set_option hygiene false in
local notation "par₊" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn ζ' α₊).symm
set_option hygiene false in
local notation "par₋" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn (-ζ') α₋).symm
set_option hygiene false in
local notation "pM" => isClosed_standardParabolicPoints_rootSet hG hi hν I
set_option hygiene false in
local notation "fM" => factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK)
set_option hygiene false in
local notation "rM" => continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
set_option hygiene false in
local notation "cM" => continuous_leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Aₛ" => SmoothRep.pullback (eₛ).symm π.obj
set_option hygiene false in
local notation "CS₊" => CompactInductionPicture dM K π.obj
set_option hygiene false in
local notation "CS₋" => CompactInductionPicture dM K π.obj.contragredient
set_option hygiene false in
local notation "CT₊" => CompactInductionPicture dL K' (SmoothRep.pullback (eₛ).symm π.obj)
set_option hygiene false in
local notation "CT₋" => CompactInductionPicture dL K'
  (SmoothRep.pullback (eₛ).symm π.obj.contragredient)
set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "zι(" z ")" => unitaryUnramifiedInclusion νM z
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "κS(" w ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM w π.obj
set_option hygiene false in
local notation "κSᵛ(" w ")" => normalizedDualCompactEquiv νM dM K uM pM hK fM cM rM π.obj w
set_option hygiene false in
local notation "κT(" w ")" => unramifiedNormalizedInductionCompactEquiv dL K' uL pL hK' hPK' νL cL
  rL w (Aₛ)
set_option hygiene false in
local notation "κTᵛ(" w ")" => normalizedDualCompactEquiv νL dL K' uL pL hK' hPK' cL rL (Aₛ) w
set_option hygiene false in
local notation "dbase" => SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm π.obj).symm
set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv dL K' dbase
set_option hygiene false in
local notation "hGM" => fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG
  standardCocharacter g
set_option hygiene false in
local notation "hδM" => modularCharacter_standardParabolicPoints hG hi hν I rfl (rootSet_subset i ν I)
set_option hygiene false in
local notation "Eᵢ(" z ")" => CompactInduction.integralDualEquiv dM uM pM rM K hK
  (compactFactorization_mem K fM) hGM hδM (twistRep z).val.obj (twistRep z).val.property.2
set_option hygiene false in
local notation "oDM(" z ", " p ", " hp ")" =>
  oppositeDualMap hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z p hp
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
set_option hygiene false in
local notation "IndL(" w ")" => (normalizedInductionFunctor dL uL).obj (Bₛ(w))
set_option hygiene false in
local notation "τ(" z ")" => (IndL(σ z₁(z))).representation.comp (lrph).symm.toMonoidHom
set_option hygiene false in
local notation "Eₗ(" z ")" => lowerDualEquiv hG hi hν I I' hζ n hn π K' hK' hPK' z
set_option hygiene false in
local notation "Pτ(" z ")" =>
  smoothDualPullbackLinearEquiv (IndL(σ z₁(z))).representation (lrph).symm
set_option hygiene false in
local notation "γ" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK :
  ℝ) : ℂ)
set_option hygiene false in
local notation "α(" z ", " p ", " hp ")" =>
  regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z p hp
set_option hygiene false in
local notation "jmk(" z ")" =>
  Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I'))
set_option hygiene false in
local notation "wT(" z ", " t ")" => lowerTestFunctional hG hi hν I I' hζ n hn π K' hK' hPK' z t
set_option hygiene false in
local notation "Mstd" => standardLeviPoints i ν (rootSet i ν I')
set_option hygiene false in
local notation "δN" => standardRadicalModulus i ν (rootSet i ν I')
set_option hygiene false in
local notation "compactTensor" z => rationalCompactCoefficientTensorEquiv hG hi hν I hK hPK π z
set_option hygiene false in
local notation "lowerCoeff" => lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "τL(" z ")" => lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z

set_option maxHeartbeats 8000000 in
/-- **Dual-identity data at one Weyl index from a lower test section.** Let `z` be a unitary
twist at which the positive continued pair `ppos` (at `x(z)`) and the negative continued pair
`pneg` (at `x(z)⁻¹`) are regular, and suppose the lower induced representation `τ_L(z)` of
`M'(F)` is admissible and irreducible with the split component acting by a unitary character.
Let `t ≠ 0` be a compact-picture section of the lower induction of the smooth dual of `π` and
`Q` an open compact subgroup of `K` and of `K0` whose points are products `ū (m u')` with `ū` in
the opposite radical, `m ∈ Q ∩ M'(F)` and `m u' ∈ Q`, on whose Levi points the modulus of `U'`
is trivial. Write `E_Q = compactFixedAverage`. If the continued compact factors `C₊` (at `x(z)`)
and `C₋` (at `x(z)⁻¹`) satisfy
`γ⁻¹ ⟨C₊ s, δ (C₋ b̌)⟩_{K'} = ⟨C₊ s, δ t⟩_{K'}` for every `s` and every section `b̌` of the
contragredient with `⟨s', b̌⟩_K = ⟨C₊ (E_Q s'), δ t⟩_{K'}` for all `s'`, then the lower
coefficients from `C.value ((compactTensor z).symm (v ⊗ ℓ))` satisfy `AverageTestDualIdentity`
along `leviRationalPointHomeomorph` for every extension `C` at `z`. The data are `σ = τ_L(z)`,
`E` the forward component map after the Jacquet projection, and `S = {lowerTestFunctional z t}`. -/
theorem averageTestDualIdentity_of_lowerTest {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {K0 : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K0 B)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
    (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (hadm : IsAdmissible τL(z)) (hirr : (τL(z)).IsIrreducible)
    (hscalar : ∃ ψ : rationalPoints A.toGrp →* ℂˣ, (∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1) ∧
      ∀ a y, τL(z) (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    (Q : OpenSubgroup (rationalPoints G)) (hQc : IsCompact (Q : Set (rationalPoints G)))
    (hQK : Q ≤ K) (hQK0 : Q.toSubgroup ≤ K0)
    (hQfac : ∀ k ∈ Q, ∃ u ∈ standardOppositeUnipotentPoints i ν (rootSet i ν I'),
      ∃ m : Mstd, (m : rationalPoints G) ∈ Q ∧
        ∃ u' ∈ standardUnipotentPoints i ν (rootSet i ν I'), (m : rationalPoints G) * u' ∈ Q ∧
          k = u * ((m : rationalPoints G) * u'))
    (hQδ : ∀ m : Mstd, (m : rationalPoints G) ∈ Q → δN m = 1)
    (t : CT₋) (ht : t ≠ 0)
    (hΓ : ∀ bv : CS₋, (∀ s : CS₊, compactPictureDualPairing dM K hK π.obj s bv =
        compactPictureDualPairing dL K' hK' (Aₛ)
          (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
            K' hK' hPK' (compactFixedAverage dM K hK Q π.obj s)) (δ t)) →
      ∀ s : CS₊, γ⁻¹ * compactPictureDualPairing dL K' hK' (Aₛ)
          (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
            K' hK' hPK' s)
          (δ (cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK
            π.obj.contragredient pneg (x(z))⁻¹ hpneg K' hK' hPK' bv)) =
        compactPictureDualPairing dL K' hK' (Aₛ)
          (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
            K' hK' hPK' s) (δ t)) :
    AverageTestDualIdentity hB hA (induced z).representation (induced z).isSmooth
      (fun m : RationalPoint F 𝐋.X => lrph m)
      (fun v ℓ m => lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  have hMN := standardLeviPoints_le_normalizer_standardOppositeUnipotentPoints hG hi hν hζ'
  have hLsm : IsSmooth τL(z) := isSmooth_comp _ (lrph).symm.continuous
    (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).isSmooth
  have hfwd0 : α(z, ppos, hppos) ≠ 0 :=
    regularForwardJacquetMap_ne_zero hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
  have hsurj : Function.Surjective α(z, ppos, hppos) := by
    have := hirr
    exact (Representation.IsIrreducible.surjective_or_eq_zero α(z, ppos, hppos)).resolve_right
      hfwd0
  have hQδ' : ∀ m : Mstd, (m : rationalPoints G) ∈ Q →
      standardHalfModulus i ν (rootSet i ν I') m = 1 ∧
        ((Jacquet.inverseHalfCharacter δN m : ℂˣ) : ℂ) = 1 := by
    intro m hm
    have h := hQδ m hm
    exact ⟨by simp [standardHalfModulus, h], by simp [Jacquet.inverseHalfCharacter_apply, h]⟩
  exact averageTestDualIdentity_of_oppositeMap hB hA (induced z).representation
    (induced z).isSmooth (SmoothRep.of τL(z) hLsm)
    ((α(z, ppos, hppos)).toLinearMap ∘ₗ jmk(z)) hadm hirr hscalar
    (jacquetComp_covariant (induced z).representation (SmoothRep.of τL(z) hLsm) α(z, ppos, hppos))
    (hsurj.comp (Jacquet.mk_surjective _ _))
    oDM(z, pneg, hpneg)
    (fun u hu ℓ => LinearMap.congr_fun (oppositeDualMap_radical hG hi hν I I' hζ n hn hζ' K hK hPK
      π K' hK' hPK' z pneg hpneg ⟨u, hu⟩) ℓ)
    (fun m => ((Jacquet.inverseHalfCharacter δN m : ℂˣ) : ℂ))
    (oppositeDualMap_levi hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z pneg hpneg)
    γ (gammaReal_complex_ne_zero (i := i) (ζ' := ζ') hG K hK)
    (fun m : RationalPoint F 𝐋.X => lrph m)
    (fun v ℓ m => lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m)
    (fun v ℓ m => regularForwardJacquetMap_coefficient hG hi hν I I' hζ n hn hζ' K hK hRefl hCST
      hPK π PM sc hsc hKL C ppos hppos pneg hpneg v ℓ (oDM(z, pneg, hpneg) ℓ).val
      (fun w => (congrArg (fun f => f.val w) (oppositeContinuedFactor_mk_eq hG hi hν I I' hζ n hn
        hζ' K hK hPK π K' hK' hPK' z pneg hpneg hMN ℓ).symm).trans
        (oppositeContinuedFactor_mk hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z pneg hpneg
          hMN ℓ w)) m)
    wT(z, t) (lowerTestFunctional_ne_zero hG hi hν I I' hζ n hn π K' hK' hPK' z t ht)
    Q hQc hQK0 hQfac hQδ'
    (compactAverageTestFunctional (induced z).representation (induced z).isSmooth
      (SmoothRep.of τL(z) hLsm) ((α(z, ppos, hppos)).toLinearMap ∘ₗ jmk(z)) wT(z, t) Q hQc)
    (fun _ => rfl)
    (fun v => oppositeDualMap_lowerTest_of_pairing hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK'
      hPK' z ppos hppos pneg hpneg Q hQc hQK t hΓ _ (fun _ => rfl) v)

end AverageIdentity

end Langlands.HarishChandraSchwartz.WeakExpansion
