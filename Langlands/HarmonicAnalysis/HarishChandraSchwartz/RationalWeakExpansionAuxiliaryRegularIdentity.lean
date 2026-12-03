import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryAverageIdentity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryCompactIdentity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryTestChoice
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCFactorRegular

/-! # Dual-identity data at one Weyl index at a factor-regular twist

At a unitary twist `z` where both signed continued c-factors of one Weyl index are regular
(`CFactorRegularAt`), the lower coefficients of every extension of the c-function satisfy
`AverageTestDualIdentity` (`averageTestDualIdentity_of_cFactorRegularAt`), for `π` square
integrable modulo the split centre, `K` special with the normalizer lift in `K` and the lower
compact `K ∩ M'(F)`. The proof chooses a nonzero smooth functional `x̌` on the positive conjugate
of `π`, a small compact open outer test subgroup `Q`, and a lower test section `t` with value
`dualConjugateLinearEquiv … π.obj x̌` on the lower test subgroup. It uses an open set of
convergent parameters to apply `pairing_continuedFactor_of_goodDomain`, then combines its
identity with `averageTestDualIdentity_of_lowerTest`. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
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

section RegularIdentity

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

set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "c₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ' α₊
set_option hygiene false in
local notation "c₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') α₋
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'
set_option hygiene false in
local notation "ιG₊" => lowerPointHom I' ζ' α₊

set_option maxHeartbeats 8000000 in
/-- **Dual-identity data at one Weyl index at a factor-regular twist.** Let `π` be square
integrable modulo the split centre, `K` a special vertex compact subgroup containing the
normalizer lift `n`, with lower compact `K ∩ M'(F)` for the lower package, and `z` a unitary
twist at which both signed continued c-factors of `n` are regular (`CFactorRegularAt`). If the
lower induced representation `τ_L(z)` of `M'(F)` is admissible and irreducible with the split
component acting by a unitary character, then for every extension `C` of the c-function at `z`
the lower coefficients from `C.value ((compactTensor z).symm (v ⊗ ℓ))` satisfy
`AverageTestDualIdentity` along `leviRationalPointHomeomorph`. -/
theorem averageTestDualIdentity_of_cFactorRegularAt {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc)
    [(rationalLeviSplitCenter I sc).Normal] [MeasurableSpace (M₁ ⧸ rationalLeviSplitCenter I sc)]
    [BorelSpace (M₁ ⧸ rationalLeviSplitCenter I sc)]
    (mu : Measure (M₁ ⧸ rationalLeviSplitCenter I sc)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup (rationalLeviSplitCenter I sc)
      (rationalLeviSplitCenter_le_center I sc hs) π.obj.representation mu)
    (hspec : IsSpecialVertexCompact ν hi K)
    (hnK : (n : rationalPoints G) ∈ K)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {K0 : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K0 B)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
    (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (hadm : IsAdmissible τL(z)) (hirr : (τL(z)).IsIrreducible)
    (hscalar : ∃ ψ : rationalPoints A.toGrp →* ℂˣ, (∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1) ∧
      ∀ a y, τL(z) (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    (hreg : CFactorRegularAt hG hi hν I I' hζ hζ' n hn K hK hPK π z) :
    AverageTestDualIdentity hB hA (induced z).representation (induced z).isSmooth
      (fun m : RationalPoint F 𝐋.X => lrph m)
      (fun v ℓ m => lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m) := by
  obtain ⟨⟨ppos, hppos⟩, ⟨pneg, hpneg⟩⟩ := hreg
  -- the nonzero functional `x̌` and its fixing neighbourhood
  have hsimple : IsSimpleModule (MonoidAlgebra ℂ M₁) π.obj.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp π.property.1
  have hntπ : Nontrivial π.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ M₁) π.obj.representation.asModule
  have hnt : Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' α₊ π.obj) := hntπ
  obtain ⟨x, hx0⟩ := exists_conjugateDual_ne_zero hG hi hν I I' hζ n hn hζ' π.obj
  obtain ⟨Wx, hWx, hWxfix⟩ := exists_nhds_dualConjugate_fixed hG hi hν I I' hζ n hn hζ' π.obj x
  obtain ⟨Wδ, hWδ, hWδ1⟩ := exists_nhds_standardRadicalModulus (i := i) (ν := ν) I'
  -- a small outer test subgroup `Q`
  obtain ⟨K₂, hK₂B, -⟩ := hB.2.mem_iff.mp Filter.univ_mem
  have hK₂ := hB.1 K₂ hK₂B
  have hW : (((K : Set (rationalPoints G)) ∩ (K₂ : Set (rationalPoints G))) ∩ Wx) ∩ Wδ ∈
      𝓝 (1 : rationalPoints G) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (K.isOpen.mem_nhds K.one_mem)
      (hK₂.2.2.1.mem_nhds K₂.one_mem)) hWx) hWδ
  let := hG.smooth
  obtain ⟨Q, hQc, hQW, hQo⟩ := exists_isOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) hW
  have hQK : Q ≤ K := fun g hg => (hQW hg).1.1.1
  have hQK0 : Q.toSubgroup ≤ K0 := fun g hg => hK₂.1 (hQW hg).1.1.2
  have hx := hWxfix Q (fun g hg => (hQW hg).1.2)
  have hQδ : ∀ m : Mstd, (m : rationalPoints G) ∈ Q → δN m = 1 :=
    fun m hm => hWδ1 m (hQW hm).2
  -- the lower test section `t`
  obtain ⟨t, htq, ht0⟩ := exists_lowerTestSection hG hi hν I I' hζ n hn hζ' π.obj K' Q x hx
  have htne : t ≠ 0 := by
    rintro rfl
    exact hx0 ((LinearEquiv.map_eq_zero_iff (dCLE π.obj)).mp ((htq 1).symm.trans rfl))
  -- an open set of convergent parameters
  obtain ⟨D, hDo, hDne, hDc, hDi⟩ := exists_goodDomain hG hi hν I I' hζ n hn K hK hPK sc hs hζ'
    π.obj mu hsq π.property.1
    (chainDomain_interior_nonempty_of_squareIntegrable hG hi hν I I' hζ n hn hζ' hK sc hs π mu
      hsq hspec hPK)
  -- the compact subgroups
  have hKL' : ∀ k : K', ιG₊ (k : rationalPoints 𝐋) ∈ K :=
    fun k => (lowerPointHom_mem_iff hG hi hν I' hζ' K K' hKL k).mp k.2
  have hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi (CommGroupScheme.groupHom ζ' ≫ i) →
      ∃ k : K', ιG₊ (k : rationalPoints 𝐋) = g :=
    fun g hg hgl => exists_lower_of_mem_levi hG hi hν I' hζ' K K' hKL (hQK hg) hgl
  have hKP := exists_lower_of_mem_parabolic hG hi hν I' hζ' K K' hKL
    (hasParabolicFactorization_of_special hi hspec)
  exact averageTestDualIdentity_of_lowerTest hG hi hν I I' hζ n hn hζ' K hK hRefl hCST hPK π PM
    sc hs hKL hB hA C hadm hirr hscalar ppos hppos pneg hpneg Q hQc hQK hQK0
    (outerTestSubgroup_factor hG hi hν I' hζ' hQo) hQδ t htne
    (fun bv hbv s => (pairing_continuedFactor_of_goodDomain hG hi hν I I' hζ n hn K hK hPK sc hs
      hζ' π.obj Q K' hK' hPK' hCST π.property.1 π.property.2 hnK hQK hKL'
      (squaredModulus_of_centralSplitTorusCharacter ψ₊ i (conjugatedCocharacter i ζ n) c₊.symm
        (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) rfl hCST hG hi)
      (squaredModulus_of_centralSplitTorusCharacter ψ₊ i
        (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) rfl
        (conjugatedCocharacter i ζ n) c₊.symm hCST hG hi)
      (squaredModulus_of_centralSplitTorusCharacter ψ₋ i
        (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) (c₊.trans c₋.symm)
        (conjugatedCocharacter i ζ n) c₋.symm hCST hG hi)
      (splitsAlong_of_special hG hi hν hspec c₊) (splitsAlong_of_special hG hi hν hspec c₋.symm)
      (splitsAlong_of_special hG hi hν hspec (c₊.trans c₋.symm))
      hQc hQo hQK' hKP x t htq ht0 hDo hDne hDc hDi hx ppos _ hppos pneg hpneg 1 bv
      (fun s' => (hbv s').trans (one_mul _).symm) s).trans (one_mul _))

end RegularIdentity

end Langlands.HarishChandraSchwartz.WeakExpansion
