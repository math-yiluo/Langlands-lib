import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsRegular
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularDecompositionSteps
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCFactorRegular
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorOpposite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegularProof

/-! # The component maps of the weak constant term at the regular points of the signed c-factors
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor Langlands.Jacquet

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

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

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn

section Coefficient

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
local notation "Aₛ" => SmoothRep.pullback (eₛ).symm π.obj
set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "compactTensor" χ => rationalCompactCoefficientTensorEquiv hG hi hν I hK hPK π χ
set_option hygiene false in
local notation "lowerCoeff" => lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "λγ" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK : ℂ)⁻¹)
set_option hygiene false in
local notation "Bπ(" y ")" => π.obj.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Bπᵛ(" y ")" => π.obj.contragredient.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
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
local notation "A₊(" z ", " v ")" => vectorLowerEquiv hG hi hν I I' hζ n hn π z
  (cFactorOfMap hG hi hν I I' hζ n hn ζ' α₊ (Bπ(x(z)))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos)
    (vectorSourceEquiv hG hi hν I π z v))
set_option hygiene false in
local notation "A₋(" z ", " ℓ ")" => vectorDualLowerEquiv hG hi hν I I' hζ n hn π z
  (cFactorOfMap hG hi hν I I' hζ n hn (-ζ') α₋ (Bπᵛ((x(z))⁻¹))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK
      π.obj.contragredient pneg (x(z))⁻¹ hpneg)
    (vectorDualSourceEquiv hG hi hν I K hK hPK π z ℓ))
set_option hygiene false in
local notation "γ" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK : ℝ) : ℂ)
set_option hygiene false in
local notation "lrph" => leviRationalPointHomeomorph i ν I'

include hG in
/-- The source gamma of the cocharacter `i ∘ ζ'` of `G` is a nonzero complex number. -/
theorem gammaReal_complex_ne_zero : γ ≠ 0 := by
  have := hG.smooth
  exact Complex.ofReal_ne_zero.mpr
    (RationalDynamicSource.gammaReal_pos_of_smooth K hK (CommGroupScheme.groupHom ζ' ≫ i)).ne'

set_option maxHeartbeats 4000000 in
/-- **The coefficient identity of one component** (Waldspurger V.1.1, proof). Let `φ` be a linear
form on the lower induced representation given by integration over `K'` against the dual
section `A₋(z, ℓ)`. Then `φ` applied to the translate by `m` of the image of the Jacquet class
of `v` under the forward component map is the source gamma times the lower coefficient at `m`
of `C.value (v ⊗ ℓ)` on the compact pictures, for any extension `C` of the full operator
`c_{P'|P}(s, ·)` regular at `z`. The continued pairs `ppos` and `pneg` are separate inputs. -/
theorem regularForwardJacquetMap_coefficient {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    (v : induced z) (ℓ : SmoothDual (induced z).representation)
    (φ : lowerInducedRepresentation hG hi hν I I' hζ n hn π z →ₗ[ℂ] ℂ)
    (hφ : ∀ w : lowerInducedRepresentation hG hi hν I I' hζ n hn π z,
      haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
      φ w = ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient) A₋(z, ℓ) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z)))) w
          (k : RationalPoint F 𝐋.X))
        ∂CompactInduction.measure K' hK')
    (m : RationalPoint F 𝐋.X) :
    φ (lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z (lrph m)
        (regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
          (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I'))
            v))) =
      γ * lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m := by
  have hα := regularForwardJacquetMap_mk hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos v
  have h1 : lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z (lrph m)
      (regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
        (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I'))
          v)) =
      (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).representation m A₊(z, v) :=
    (congrArg (fun x => lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z (lrph m) x)
      hα).trans (congrArg (fun g => (lowerInducedRepresentation hG hi hν I I' hζ n hn π z
        ).representation g A₊(z, v)) ((lrph).symm_apply_apply m))
  have hv := cValueTensorCoefficient_vectorForm hG hi hν I I' hζ n hn hζ' K hK hRefl hCST hPK π
    PM sc hsc hKL C ppos hppos pneg hpneg v ℓ m
  have hγ : γ * γ⁻¹ = 1 := mul_inv_cancel₀ (gammaReal_complex_ne_zero hG K hK)
  refine (congrArg φ h1).trans ((hφ _).trans ?_)
  refine ((one_mul _).symm.trans (congrArg (· * _) hγ.symm)).trans ((mul_assoc _ _ _).trans ?_)
  exact congrArg (γ * ·) hv.symm

end Coefficient

section Assembly

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  [MeasurableSpace (M₁ ⧸ CM)] [BorelSpace (M₁ ⧸ CM)]
  (mu : Measure (M₁ ⧸ CM)) [mu.IsHaarMeasure]
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)
  (Q : unitaryUnramifiedCharacters νM → Prop)

set_option hygiene false in
local notation "K'(" s ")" => lowerK hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hRefl hCST π
  (PM s)
set_option hygiene false in
local notation "hK'(" s ")" => lowerK_isCompact hG hi hν I I' hζ (R.normalizer s) (R.levi_le s)
  hRefl hCST π (PM s)
set_option hygiene false in
local notation "hPK'(" s ")" => lowerPackage_iwasawa hG hi hν I I' hζ (R.normalizer s)
  (R.levi_le s) hRefl hCST π (PM s)

set_option linter.overlappingInstances false in
omit [BorelSpace (M₁ ⧸ CM)] in
set_option maxHeartbeats 8000000 in
/-- **The component maps at the regular points of the signed c-factors** (Waldspurger V.1.1,
proof, assertion (1) and the definition of `c_{P'|P}(s, ω)`). If at every point of `Q` both signed
continued c-factors of every Weyl index are regular (`CFactorRegularAt`), then
`WeakJacquetRegularMapsOnStatement` holds for `Q`. Its conclusion concerns the twists of `Q` that
are also regular for the normalizer (`regularUnitaryTwists`), a premise of the statement. There
`τ_s` is the lower induced representation on `M'(F)` (irreducible and pairwise inequivalent by
`lowerInducedRegular`), `α_s` is
`regularForwardJacquetMap` for a regular positive continued pair, `β_s` is
`oppositeContinuedFactor` for a regular negative continued pair and the compact subgroup
`K' = K ∩ M'(F)` of the lower density package, and the coefficient identity is
`regularForwardJacquetMap_coefficient`. -/
theorem weakJacquetRegularMapsOn_of_cFactorRegular [BorelSpace (M₁ ⧸ CM)]
    (hQ : ∀ z, Q z → ∀ s, CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s)
      K hKc hPK π z) :
    WeakJacquetRegularMapsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST PG hA
      R PM Q := by
  intro hsq _ _ _ hN χ hχ hQχ C K₀ B hB hmem _ D j
  have hF := lowerInducedLevi_family_of_regular hG hi hν I I' hζ sc hs π mu hA R
    (lowerInducedRegular hG hi hν I I' hζ sc hs π mu) hsq χ hχ
  obtain ⟨hadm, hirr, hne, hrest⟩ := hF
  obtain ⟨ψ, hψ, hscalar⟩ := hrest
  choose ppos hppos using fun s => (hQ χ hQχ s).1
  choose pneg hpneg using fun s => (hQ χ hQχ s).2
  refine ⟨fun s => lowerInducedRepresentation hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π χ,
    fun s => inferInstance, fun s => inferInstance,
    fun s => lowerInducedLeviRepresentation hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π χ,
    hadm, hirr, hne, ψ, hψ, hscalar,
    fun s => regularForwardJacquetMap hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hζ' K hKc
      hPK π χ (ppos s) (hppos s),
    fun s => oppositeContinuedFactor hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hζ' K hKc
      hPK π K'(s) hK'(s) hPK'(s) χ (pneg s) (hpneg s) D.hMN,
    fun s => regularForwardJacquetMap_ne_zero hG hi hν I I' hζ (R.normalizer s) (R.levi_le s)
      hζ' K hKc hPK π χ (ppos s) (hppos s),
    fun s => oppositeContinuedFactor_ne_zero hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hζ'
      K hKc hPK π K'(s) hK'(s) hPK'(s) χ (pneg s) (hpneg s) D.hMN, ?_⟩
  intro v ℓ m s
  exact regularForwardJacquetMap_coefficient hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hζ'
    K hKc hRefl hCST hPK π (PM s) sc hs (hN s).lower (C s) (ppos s) (hppos s) (pneg s) (hpneg s)
    v ℓ _ (fun w => oppositeContinuedFactor_mk hG hi hν I I' hζ (R.normalizer s) (R.levi_le s)
      hζ' K hKc hPK π K'(s) hK'(s) hPK'(s) χ (pneg s) (hpneg s) D.hMN ℓ w) m

end Assembly

end Langlands.HarishChandraSchwartz.WeakExpansion
