import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueContinuedPairs

/-! # Vector form of the continued compact factors -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uI uW

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.Plancherel

section TwistCongr

open Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {P M U : Subgroup G} {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hU : IsClosed (U : Set G)) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (A : SmoothRep.{0, uG, uV} ℂ M)

local notation "B(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "κ(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z

/-- Twists of one representation by equal unramified characters, as an equivalence that is the
identity on the common carrier. -/
def unramifiedTwistCongrEquiv {z w : unramifiedCharacters ν} (hzw : z = w) :
    (B(z)).representation.Equiv (B(w)).representation :=
  equivOfRepresentationEq (by subst hzw; rfl)

/-- Normalized induction of the twists by equal unramified characters, as an equivalence that is
the identity on functions. -/
def inducedTwistCongrEquiv {z w : unramifiedCharacters ν} (hzw : z = w) :
    ((normalizedInductionFunctor h hU).obj (B(z))).representation.Equiv
      ((normalizedInductionFunctor h hU).obj (B(w))).representation :=
  normalizedInductionEquivOfEquiv h hU (unramifiedTwistCongrEquiv ν A hzw)

/-- The compact chart at `w` of the transport of `f` is the compact chart at `z` of `f`. -/
theorem unramifiedNormalizedInductionCompactEquiv_twistCongr {z w : unramifiedCharacters ν}
    (hzw : z = w) (f : (normalizedInductionFunctor h hU).obj (B(z))) :
    κ(w) A (inducedTwistCongrEquiv ν h hU A hzw f) = κ(z) A f :=
  Subtype.ext (Subtype.ext (funext fun _ => rfl))

/-- The inverse compact chart at `w` after the compact chart at `z` is the transport along
`z = w`. -/
theorem unramifiedNormalizedInductionCompactEquiv_symm_twistCongr {z w : unramifiedCharacters ν}
    (hzw : z = w) (f : (normalizedInductionFunctor h hU).obj (B(z))) :
    (κ(w) A).symm (κ(z) A f) = inducedTwistCongrEquiv ν h hU A hzw f :=
  (congrArg (κ(w) A).symm
    (unramifiedNormalizedInductionCompactEquiv_twistCongr ν h K hU hP hK hPK hν hr A hzw f).symm).trans
    (Representation.Equiv.symm_apply_apply _ _)

local notation "Bᵛ(" z ")" => A.contragredient.twist (z).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker ν z)

/-- Normalized induction of the inverse-parameter identification of the smooth dual of a
twist. -/
def inducedDualTwistEquiv (z : unramifiedCharacters ν) :
    ((normalizedInductionFunctor h hU).obj (B(z)).contragredient).representation.Equiv
      ((normalizedInductionFunctor h hU).obj (Bᵛ(z⁻¹))).representation :=
  normalizedInductionEquivOfEquiv h hU (normalizedDualTwistEquiv ν A z)

/-- The dual compact chart is the compact chart at the inverse parameter after
`inducedDualTwistEquiv`. -/
theorem normalizedDualCompactEquiv_eq (z : unramifiedCharacters ν)
    (f : (normalizedInductionFunctor h hU).obj (B(z)).contragredient) :
    normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z f =
      κ(z⁻¹) A.contragredient (inducedDualTwistEquiv ν h hU A z f) :=
  rfl

variable {A' : SmoothRep.{0, uG, uW} ℂ M}
  (e : A'.representation.Equiv A.contragredient.representation)

local notation "B'(" z ")" => A'.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)

/-- For an equivalence `e` of a representation `A'` with the smooth dual of `A`, the twist of `A'`
by `w'` is identified with the smooth dual of the twist of `A` by `w` when `w' = w⁻¹`. -/
def dualTwistComparison {w w' : unramifiedCharacters ν} (hw : w' = w⁻¹) :
    (B'(w')).representation.Equiv (B(w)).contragredient.representation :=
  (unramifiedTwistCongrEquiv ν A' hw).trans
    ((Langlands.twistEquiv (w⁻¹).val.toMonoidHom e).trans (normalizedDualTwistEquiv ν A w).symm)

/-- The inverse dual compact chart after the coefficient transport of `e` and the compact chart
at `w'` is the normalized induction of `dualTwistComparison`. -/
theorem normalizedDualCompactEquiv_symm_comparison {w w' : unramifiedCharacters ν}
    (hw : w' = w⁻¹) (f : (normalizedInductionFunctor h hU).obj (B'(w'))) :
    (normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A w).symm
        (compactInductionPictureEquiv h K e (κ(w') A' f)) =
      normalizedInductionEquivOfEquiv h hU (dualTwistComparison ν A e hw) f := by
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext (Subtype.ext (funext fun k => ?_))
  exact ((normalizedDualTwistEquiv ν A w).apply_symm_apply (e (eval _ _ f (k : G)))).symm

end TwistCongr

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor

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
local notation "X" => unramifiedCharacters ν₀
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor dM uM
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

local instance cVectorFormPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

section Chart

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (B : SmoothRep.{0, u, uV} ℂ M₁)

set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "Bconj(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "par" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ)
set_option hygiene false in
local notation "Bz(" y ")" => B.twist (Φ y).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ y))

variable (p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)))
  (y : X) (hy : par y ∈ p.regularRegion)
  (K' : OpenSubgroup (rationalPoints 𝐋))
  (hK' : IsCompact (K' : Set (rationalPoints 𝐋)))
  (hPK' : ∀ g : rationalPoints 𝐋, ∃ q : parabolic χs, ∃ k : K', g = (q : _) * (k : _))

set_option hygiene false in
local notation "CS" => CompactInductionPicture dM K B
set_option hygiene false in
local notation "CL" => CompactInductionPicture dL K' (SmoothRep.pullback (eₛ).symm B)
set_option hygiene false in
local notation "κM" => unramifiedNormalizedInductionCompactEquiv dM K uM
  (isClosed_standardParabolicPoints_rootSet hG hi hν I) hK
  (factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK))
  νM (continuous_leviRationalNormCharacters i ν I)
  (continuous_projection_standard hG hi hν (rootSet_subset i ν I) dM) (Φ y) B
set_option hygiene false in
local notation "κₛ" => unramifiedNormalizedInductionCompactEquiv dL K' uL pL hK' hPK' νL cL rL
  (σ (Φ y)) (SmoothRep.pullback (eₛ).symm B)
set_option hygiene false in
local notation "lowerEq" => normalizedInductionEquivOfEquiv dL uL
  (twistPullbackEquiv hG hi hν I I' hζ n hn B (Φ y))
set_option hygiene false in
local notation "Fcont" => cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(y))
  (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p y hy)

set_option maxHeartbeats 1000000 in
/-- The continued compact factor, held as an abstract operator `P`, on the compact chart of a
vector `f` of the normalized induction of the twist by `Φ y` is the lower compact chart of the
lower twist transport of the descended map at `f`. -/
theorem cFactorContinuedOnCompact_chart {P : CS →ₗ[ℂ] CL}
    (hP : cFactorContinuedOnCompact hG hi hν I I' hζ n hn α hα K hK hPK B p y hy K' hK' hPK' = P)
    (f : (Source).obj (Bz(y))) :
    P (κM f) = κₛ (lowerEq (Fcont f)) := by
  subst hP
  exact (DFunLike.congr_fun
    (cFactorContinuedOnCompact_eq hG hi hν I I' hζ n hn α hα K hK hPK B p y hy K' hK' hPK')
      (κM f)).symm.trans
    (congrArg (fun g => κₛ (lowerEq (Fcont g))) ((κM).symm_apply_apply f))

end Chart

section Vector

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  (K' : OpenSubgroup (rationalPoints 𝐋))
  (hK' : IsCompact (K' : Set (rationalPoints 𝐋)))
  (hPK' : ∀ g : rationalPoints 𝐋, ∃ q : parabolic χs, ∃ k : K', g = (q : _) * (k : _))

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
local notation "Bπ(" y ")" => π.obj.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Bπᵛ(" y ")" => π.obj.contragredient.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
set_option hygiene false in
local notation "κS(" w ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM w π.obj
set_option hygiene false in
local notation "κSᵛ(" w ")" => normalizedDualCompactEquiv νM dM K uM pM hK fM cM rM π.obj w
set_option hygiene false in
local notation "κT(" w ")" => unramifiedNormalizedInductionCompactEquiv dL K' uL pL hK' hPK' νL cL rL w (Aₛ)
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

omit [LocallyOfFiniteType G.X.hom] in
/-- The transported parameter `x = Φ⁻¹ z` of a unitary character `z` is carried back to `z`. -/
theorem leviParameter_apply_symm (z : unitaryUnramifiedCharacters νM) : Φ x(z) = zι(z) :=
  (Φ).apply_symm_apply _

omit [LocallyOfFiniteType G.X.hom] in
/-- The transported parameter of `z⁻¹`: `Φ (x⁻¹) = z⁻¹`. -/
theorem leviParameter_apply_symm_inv (z : unitaryUnramifiedCharacters νM) :
    Φ (x(z))⁻¹ = (zι(z))⁻¹ :=
  (map_inv (Φ) _).trans (congrArg Inv.inv (leviParameter_apply_symm I z))

/-- The lower parameter of `x⁻¹` is the inverse of the lower parameter of `z`. -/
theorem lowerParameter_apply_symm_inv (z : unitaryUnramifiedCharacters νM) :
    σ (Φ (x(z))⁻¹) = (σ zι(z))⁻¹ :=
  (congrArg σ (leviParameter_apply_symm_inv I z)).trans (map_inv σ _)

/-- **The source transport on vectors.** The normalized induction of the twist of `π` by the
unitary character `z` is the normalized induction of the twist by `Φ x`, where `x = Φ⁻¹ z`; the
equivalence is the identity on functions. -/
def vectorSourceEquiv (z : unitaryUnramifiedCharacters νM) :
    (induced z).representation.Equiv ((Source).obj (Bπ(x(z)))).representation :=
  inducedTwistCongrEquiv νM dM uM π.obj (leviParameter_apply_symm I z).symm

/-- **The lower transport on vectors.** From the normalized induction of the pullback of the
twist of `π` by `Φ x` to the normalized induction of the twist of the pullback by `σ z`: the
induced pullback-twist identification followed by the equality `σ (Φ x) = σ z`. -/
def vectorLowerEquiv (z : unitaryUnramifiedCharacters νM) :
    ((normalizedInductionFunctor dL uL).obj
        (SmoothRep.pullback (eₛ).symm (Bπ(x(z))))).representation.Equiv
      ((normalizedInductionFunctor dL uL).obj (Bₛ(σ z₁(z)))).representation :=
  (normalizedInductionEquivOfEquiv dL uL
    (twistPullbackEquiv hG hi hν I I' hζ n hn π.obj (Φ x(z)))).trans
    (inducedTwistCongrEquiv νL dL uL (Aₛ) (congrArg σ (leviParameter_apply_symm I z)))

/-- **The dual source transport on vectors.** From the smooth dual of the normalized induction of
the twist by `z` to the normalized induction of the twist of the smooth dual of `π` by
`Φ (x⁻¹)`: the integral duality of compact induction, the inverse-parameter identification of
the smooth dual of a twist, and the equality `z⁻¹ = Φ (x⁻¹)`. -/
def vectorDualSourceEquiv (z : unitaryUnramifiedCharacters νM) :
    (induced z).contragredient.representation.Equiv
      ((Source).obj (Bπᵛ((x(z))⁻¹))).representation :=
  haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  (Eᵢ(z)).trans ((Langlands.Plancherel.inducedDualTwistEquiv νM dM uM π.obj zι(z)).trans
    (inducedTwistCongrEquiv νM dM uM π.obj.contragredient
      (leviParameter_apply_symm_inv I z).symm))

/-- **The dual lower transport on vectors.** From the normalized induction of the pullback of
the twist of the smooth dual of `π` by `Φ (x⁻¹)` to the normalized induction of the smooth dual
of the twist of the pullback of `π` by `σ z`. -/
def vectorDualLowerEquiv (z : unitaryUnramifiedCharacters νM) :
    ((normalizedInductionFunctor dL uL).obj
        (SmoothRep.pullback (eₛ).symm (Bπᵛ((x(z))⁻¹)))).representation.Equiv
      ((normalizedInductionFunctor dL uL).obj (Bₛ(σ z₁(z))).contragredient).representation :=
  (normalizedInductionEquivOfEquiv dL uL
    (twistPullbackEquiv hG hi hν I I' hζ n hn π.obj.contragredient (Φ (x(z))⁻¹))).trans
    (normalizedInductionEquivOfEquiv dL uL
      (dualTwistComparison νL (Aₛ) dbase (lowerParameter_apply_symm_inv hG hi hν I I' hζ n hn z)))

theorem vectorSourceEquiv_apply (z : unitaryUnramifiedCharacters νM) (v : induced z) :
    vectorSourceEquiv hG hi hν I π z v =
      inducedTwistCongrEquiv νM dM uM π.obj (leviParameter_apply_symm I z).symm v :=
  rfl

theorem vectorLowerEquiv_apply (z : unitaryUnramifiedCharacters νM)
    (f : (normalizedInductionFunctor dL uL).obj (SmoothRep.pullback (eₛ).symm (Bπ(x(z))))) :
    vectorLowerEquiv hG hi hν I I' hζ n hn π z f =
      inducedTwistCongrEquiv νL dL uL (Aₛ) (congrArg σ (leviParameter_apply_symm I z))
        (normalizedInductionEquivOfEquiv dL uL
          (twistPullbackEquiv hG hi hν I I' hζ n hn π.obj (Φ x(z))) f) :=
  rfl

theorem vectorDualSourceEquiv_apply (z : unitaryUnramifiedCharacters νM)
    (ℓ : SmoothDual (induced z).representation) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    vectorDualSourceEquiv hG hi hν I K hK hPK π z ℓ =
      inducedTwistCongrEquiv νM dM uM π.obj.contragredient (leviParameter_apply_symm_inv I z).symm
        (Langlands.Plancherel.inducedDualTwistEquiv νM dM uM π.obj zι(z) (Eᵢ(z) ℓ)) :=
  rfl

theorem vectorDualLowerEquiv_apply (z : unitaryUnramifiedCharacters νM)
    (f : (normalizedInductionFunctor dL uL).obj
      (SmoothRep.pullback (eₛ).symm (Bπᵛ((x(z))⁻¹)))) :
    vectorDualLowerEquiv hG hi hν I I' hζ n hn π z f =
      normalizedInductionEquivOfEquiv dL uL
        (dualTwistComparison νL (Aₛ) dbase (lowerParameter_apply_symm_inv hG hi hν I I' hζ n hn z))
        (normalizedInductionEquivOfEquiv dL uL
          (twistPullbackEquiv hG hi hν I I' hζ n hn π.obj.contragredient (Φ (x(z))⁻¹)) f) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- **Vector form of the positive continued factor.** Let `p₊` be a continued pair of the positive
factor regular at the auxiliary parameter of `x = Φ⁻¹ z`, and let `P` be its continued compact
factor at `x`. For a vector `v` of the normalized induction of the twist by `z`, the lower
section `(κT (σ z))⁻¹ (P (κS z v))` is the lower transport of the descended map of the continued
intertwiner at the source transport of `v`. -/
theorem cFactorContinued_vector_pos (z : unitaryUnramifiedCharacters νM)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion) {P : CS₊ →ₗ[ℂ] CT₊}
    (hP : cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
      K' hK' hPK' = P)
    (v : induced z) :
    (κT(σ z₁(z))).symm (P (κS(zι(z)) v)) =
      vectorLowerEquiv hG hi hν I I' hζ n hn π z
        (cFactorOfMap hG hi hν I I' hζ n hn ζ' α₊ (Bπ(x(z)))
          (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos)
          (vectorSourceEquiv hG hi hν I π z v)) := by
  have h₁ : κS(zι(z)) v = κS(Φ x(z)) (vectorSourceEquiv hG hi hν I π z v) :=
    (Langlands.Plancherel.unramifiedNormalizedInductionCompactEquiv_twistCongr νM dM K uM pM hK fM
      cM rM π.obj (leviParameter_apply_symm I z).symm v).symm
  have h₂ := cFactorContinuedOnCompact_chart hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z)
    hppos K' hK' hPK' hP (vectorSourceEquiv hG hi hν I π z v)
  refine (congrArg (fun u => (κT(σ z₁(z))).symm (P u)) h₁).trans ?_
  refine (congrArg (fun u => (κT(σ z₁(z))).symm u) h₂).trans ?_
  refine (Langlands.Plancherel.unramifiedNormalizedInductionCompactEquiv_symm_twistCongr νL dL K'
    uL pL hK' hPK' cL rL (Aₛ) (congrArg σ (leviParameter_apply_symm I z)) _).trans ?_
  exact (vectorLowerEquiv_apply hG hi hν I I' hζ n hn π z _).symm

set_option maxHeartbeats 1000000 in
/-- **Vector form of the negative continued factor.** Let `p₋` be a continued pair of the negative
factor regular at the auxiliary parameter of `x⁻¹`, and let `Q` be its continued compact factor at
`x⁻¹`. For a smooth functional `ℓ` on the normalized induction of the twist by `z`, the lower dual
section `(κTᵛ (σ z))⁻¹ (δ (Q (κSᵛ z (Eᵢ ℓ))))` is the dual lower transport of the descended map of
the continued intertwiner at the dual source transport of `ℓ`. -/
theorem cFactorContinued_vector_neg (z : unitaryUnramifiedCharacters νM)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion) {Q : CS₋ →ₗ[ℂ] CT₋}
    (hQ : cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
      pneg (x(z))⁻¹ hpneg K' hK' hPK' = Q)
    (ℓ : SmoothDual (induced z).representation) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    (κTᵛ(σ z₁(z))).symm (δ (Q (κSᵛ(zι(z)) (Eᵢ(z) ℓ)))) =
      vectorDualLowerEquiv hG hi hν I I' hζ n hn π z
        (cFactorOfMap hG hi hν I I' hζ n hn (-ζ') α₋ (Bπᵛ((x(z))⁻¹))
          (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK
            π.obj.contragredient pneg (x(z))⁻¹ hpneg)
          (vectorDualSourceEquiv hG hi hν I K hK hPK π z ℓ)) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  have h₁ : κSᵛ(zι(z)) (Eᵢ(z) ℓ) =
      unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM (Φ (x(z))⁻¹)
        π.obj.contragredient (vectorDualSourceEquiv hG hi hν I K hK hPK π z ℓ) :=
    (Langlands.Plancherel.normalizedDualCompactEquiv_eq νM dM K uM pM hK fM cM rM π.obj zι(z)
      (Eᵢ(z) ℓ)).trans
      (Langlands.Plancherel.unramifiedNormalizedInductionCompactEquiv_twistCongr νM dM K uM pM hK
        fM cM rM π.obj.contragredient (leviParameter_apply_symm_inv I z).symm _).symm
  have h₂ := cFactorContinuedOnCompact_chart hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK
    π.obj.contragredient pneg (x(z))⁻¹ hpneg K' hK' hPK' hQ
    (vectorDualSourceEquiv hG hi hν I K hK hPK π z ℓ)
  refine (congrArg (fun u => (κTᵛ(σ z₁(z))).symm (δ (Q u))) h₁).trans ?_
  refine (congrArg (fun u => (κTᵛ(σ z₁(z))).symm (δ u)) h₂).trans ?_
  refine (Langlands.Plancherel.normalizedDualCompactEquiv_symm_comparison νL dL K' uL pL hK' hPK'
    cL rL (Aₛ) dbase (lowerParameter_apply_symm_inv hG hi hν I I' hζ n hn z) _).trans ?_
  exact (vectorDualLowerEquiv_apply hG hi hν I I' hζ n hn π z _).symm

end Vector

section Coefficient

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

set_option maxHeartbeats 1600000 in
/-- **The lower coefficient of a c-value in vector form.** Under the hypotheses of
`cExtensionAt_value_eq_continuedPairs`, the lower coefficient at `m` of the value of any regular
extension at `z` on the compact picture of `v ⊗ ℓ` is the inverse source gamma times the compact
integral over `K'` of the pairing of the extended section `A₋` at `k` with the extended section
`A₊` at `k m`. Here `A₊` is the lower transport of the descended map of the positive continued
intertwiner at the source transport of `v`, and `A₋` the dual lower transport of the descended
map of the negative continued intertwiner at the dual source transport of `ℓ`. -/
theorem cValueTensorCoefficient_vectorForm {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    (v : induced z) (ℓ : SmoothDual (induced z).representation) (m : RationalPoint F 𝐋.X) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m =
      λγ * ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient) A₋(z, ℓ) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z))))
          A₊(z, v) ((k : RationalPoint F 𝐋.X) * m))
        ∂CompactInduction.measure K' hK' := by
  have hexP : ∃ P : CS₊ →ₗ[ℂ] CT₊, cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK
      π.obj ppos x(z) hppos K' hK' hPK' = P := ⟨_, rfl⟩
  have hexQ : ∃ Q : CS₋ →ₗ[ℂ] CT₋, cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK
      hPK π.obj.contragredient pneg (x(z))⁻¹ hpneg K' hK' hPK' = Q := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hexP
  obtain ⟨Q, hQ⟩ := hexQ
  have h := cValueTensorCoefficient_of_continuedPairs hG hi hν I I' hζ hζ' n hn K hK hRefl hCST
    hPK π PM sc hsc hKL C ppos hppos pneg hpneg P Q hP hQ v ℓ m
  have hvpos := cFactorContinued_vector_pos hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z ppos
    hppos hP v
  have hvneg := cFactorContinued_vector_neg hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z pneg
    hpneg hQ ℓ
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  exact h.trans (congrArg₂ (fun a b => λγ * ∫ k : K', smoothDualPairing
      (Bₛ(σ z₁(z))).representation
      (Induction.eval (parabolic χs)
        (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient) a k)
      (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z)))) b
        ((k : RationalPoint F 𝐋.X) * m))
      ∂CompactInduction.measure K' hK') hvneg hvpos)

end Coefficient

end Langlands.HarishChandraSchwartz.WeakExpansion
