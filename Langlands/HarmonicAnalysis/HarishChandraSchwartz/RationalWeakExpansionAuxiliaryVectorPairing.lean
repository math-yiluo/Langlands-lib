import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsOn
import Langlands.Representation.Plancherel.CompactPictureNondegeneracy

/-! # The component maps of the regular-point weak expansion in compact pictures

The forward component map `regularForwardJacquetMap` and the opposite map on smooth functionals
`oppositeDualMap` are read in the fixed compact pictures: the value of the opposite map of a
smooth functional `ℓ` at the forward image of the Jacquet class of `v` is the compact pairing
over `K'` of `P (κS z v)` with `δ (Q (κSᵛ z (Eᵢ ℓ)))` (`oppositeDualMap_apply_forward`).
Here `P` and `Q` are the continued signed compact factors, `κS` and `κSᵛ` the source compact
charts, `Eᵢ` the source integral duality, and `δ` the lower section equivalence for
`contragredientPullbackIso`. On the source side, the compact pairing over `K` with the dual
chart of `Eᵢ ℓ` is `ℓ` on the inverse chart (`compactPictureDualPairing_integralDual`). The chart
carries averages over compact open subgroups contained in `K` to `compactFixedAverage`
(`unramifiedNormalizedInductionCompactEquiv_averageMap`). -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uI

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.Plancherel

section Chart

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
local notation "κᵛ(" z ")" => normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z

/-- The inverse compact chart takes the value of the compact-picture section at points of `K`. -/
theorem unramifiedNormalizedInductionCompactEquiv_symm_eval (z : unramifiedCharacters ν)
    (f : CompactInductionPicture h K A) (k : K) :
    eval P (inducingRepresentation h hU (B(z))) ((κ(z) A).symm f) (k : G) =
      eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A) f k :=
  congrArg (fun g => eval (P.comap K.toSubgroup.subtype)
    (compactPictureInducingRepresentation h K A) g k) ((κ(z) A).apply_symm_apply f)

/-- The inverse dual compact chart takes, at points of `K`, the functional of the compact-picture
section of the smooth contragredient. -/
theorem normalizedDualCompactEquiv_symm_pairing (z : unramifiedCharacters ν)
    (a : CompactInductionPicture h K A.contragredient) (k : K) (x : A) :
    smoothDualPairing (B(z)).representation
        (eval P (inducingRepresentation h hU (B(z)).contragredient) ((κᵛ(z)).symm a) (k : G)) x =
      smoothDualPairing A.representation
        (eval (P.comap K.toSubgroup.subtype)
          (compactPictureInducingRepresentation h K A.contragredient) a k) x :=
  congrArg (fun φ => smoothDualPairing A.representation φ x)
    (congrArg (fun g => eval (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A.contragredient) g k) ((κᵛ(z)).apply_symm_apply a))

variable [MeasurableSpace G] [BorelSpace G]

/-- The compact pairing over `K` of two compact-picture sections is the integral over `K` of the
pairing of the corresponding twisted sections, read through the inverse charts. -/
theorem integral_chart_eq_compactPictureDualPairing (z : unramifiedCharacters ν)
    (b : CompactInductionPicture h K A) (a : CompactInductionPicture h K A.contragredient) :
    ∫ k : K, smoothDualPairing (B(z)).representation
        (eval P (inducingRepresentation h hU (B(z)).contragredient) ((κᵛ(z)).symm a) (k : G))
        (eval P (inducingRepresentation h hU (B(z))) ((κ(z) A).symm b) (k : G))
        ∂CompactInduction.measure K hK =
      compactPictureDualPairing h K hK A b a := by
  unfold compactPictureDualPairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change smoothDualPairing (B(z)).representation
      (eval P (inducingRepresentation h hU (B(z)).contragredient) ((κᵛ(z)).symm a) (k : G))
      (eval P (inducingRepresentation h hU (B(z))) ((κ(z) A).symm b) (k : G)) = _
  rw [unramifiedNormalizedInductionCompactEquiv_symm_eval ν h K hU hP hK hPK hν hr A z b k]
  exact normalizedDualCompactEquiv_symm_pairing ν h K hU hP hK hPK hν hr A z a k _

/-- The same identity with the twisted sections given as variables. -/
theorem integral_eq_compactPictureDualPairing_of_eq (z : unramifiedCharacters ν)
    (b : CompactInductionPicture h K A) (a : CompactInductionPicture h K A.contragredient)
    (w : (normalizedInductionFunctor h hU).obj (B(z)))
    (w' : (normalizedInductionFunctor h hU).obj (B(z)).contragredient)
    (hw : w = (κ(z) A).symm b) (hw' : w' = (κᵛ(z)).symm a) :
    ∫ k : K, smoothDualPairing (B(z)).representation
        (eval P (inducingRepresentation h hU (B(z)).contragredient) w' (k : G))
        (eval P (inducingRepresentation h hU (B(z))) w (k : G))
        ∂CompactInduction.measure K hK =
      compactPictureDualPairing h K hK A b a := by
  subst hw hw'
  exact integral_chart_eq_compactPictureDualPairing ν h K hU hP hK hPK hν hr A z b a

end Chart

section Average

open Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Averaging over a compact open subgroup `Q` of `G` contained in an open subgroup `K` is
averaging over `Q` as a compact open subgroup of `K` for the restricted representation. -/
theorem averageMap_eq_restrict (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup G) (Q : OpenSubgroup G) (hQ : IsCompact (Q : Set G))
    (Q' : OpenSubgroup K) (hQ' : IsCompact (Q' : Set K))
    (hQQ' : ∀ g : G, g ∈ Q ↔ ∃ k : K, k ∈ Q' ∧ (k : G) = g)
    (hρK : IsSmooth (ρ.comp K.toSubgroup.subtype)) (v : V) :
    Compact.averageMap ρ hρ Q hQ v =
      Compact.averageMap (ρ.comp K.toSubgroup.subtype) hρK Q' hQ' v := by
  have ho : Compact.orbit (ρ.comp Q.toSubgroup.subtype) v =
      Compact.orbit ((ρ.comp K.toSubgroup.subtype).comp Q'.toSubgroup.subtype) v := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨k, hk, hkq⟩ := (hQQ' q).mp q.property
      exact ⟨⟨k, hk⟩, by
        change ρ (k : G) v = ρ (q : G) v
        rw [hkq]⟩
    · rintro ⟨k, rfl⟩
      have hk : ((k : K) : G) ∈ Q := (hQQ' _).mpr ⟨k, k.property, rfl⟩
      exact ⟨⟨_, hk⟩, rfl⟩
  change Compact.orbitMean _ v = Compact.orbitMean _ v
  unfold Compact.orbitMean
  rw [ho]

end Average

section ChartAverage

open Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hU : IsClosed (U : Set G)) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (A : SmoothRep.{0, uG, uV} ℂ M)

local notation "B(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "κ(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The compact chart carries the average over an open compact subgroup `Q ≤ K` of the twisted
normalized induction to the average `compactFixedAverage` over `Q ∩ K` of the compact picture. -/
theorem unramifiedNormalizedInductionCompactEquiv_averageMap (z : unramifiedCharacters ν)
    (Q : OpenSubgroup G) (hQ : IsCompact (Q : Set G)) (hQK : Q ≤ K)
    (f : (normalizedInductionFunctor h hU).obj (B(z))) :
    κ(z) A (Compact.averageMap ((normalizedInductionFunctor h hU).obj (B(z))).representation
        ((normalizedInductionFunctor h hU).obj (B(z))).isSmooth Q hQ f) =
      compactFixedAverage h K hK Q A (κ(z) A f) := by
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  have hρK : IsSmooth (((normalizedInductionFunctor h hU).obj (B(z))).representation.comp
      K.toSubgroup.subtype) :=
    isSmooth_comp K.toSubgroup.subtype continuous_subtype_val
      ((normalizedInductionFunctor h hU).obj (B(z))).isSmooth
  have hQQ' : ∀ g : G, g ∈ Q ↔ ∃ k : K, k ∈ compactFixedOpenSubgroup K Q ∧ (k : G) = g :=
    fun g => ⟨fun hg => ⟨⟨g, hQK hg⟩, hg, rfl⟩, fun ⟨k, hk, hkg⟩ => hkg ▸ hk⟩
  rw [averageMap_eq_restrict _ _ K Q hQ (compactFixedOpenSubgroup K Q)
    (isCompact_compactFixedOpenSubgroup K hK Q) hQQ' hρK f]
  exact LinearMap.congr_fun (Compact.averageMap_commute _ _ hρK
    (smoothInduced_smooth (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A))
    (compactFixedOpenSubgroup K Q) (isCompact_compactFixedOpenSubgroup K hK Q)
    (κ(z) A).toIntertwiningMap) f

end ChartAverage

section IntegralDual

open Induction MeasureTheory.Measure

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {P M U : Subgroup G} [LocallyCompactSpace P] {I : Type uI}
  (ν : I → (M →* ℝ≥0ˣ)) (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hU : IsClosed (U : Set G)) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hPK₂ : ∀ g : G, ∃ q ∈ P, ∃ k ∈ K, g = q * k)
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (hG : ∀ g : G, modularCharacter g = 1)
  (hδ : ∀ q : P, modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
  (A : SmoothRep.{0, uG, uV} ℂ M)

local notation "B(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "κ(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z
local notation "κᵛ(" z ")" => normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z

/-- **The dual chart of the integral dual.** For a smooth functional `ℓ` on the normalized
induction of the twist by `z`, the compact pairing over `K` of a compact-picture section `s` with
the dual chart of the integral dual of `ℓ` (`CompactInduction.integralDualEquiv`) is `ℓ` at the
inverse chart of `s`. -/
theorem compactPictureDualPairing_integralDualEquiv (z : unramifiedCharacters ν)
    (hA : (B(z)).IsAdmissible)
    (ℓ : SmoothDual ((normalizedInductionFunctor h hU).obj (B(z))).representation)
    (s : CompactInductionPicture h K A) :
    compactPictureDualPairing h K hK A s
        (κᵛ(z) (CompactInduction.integralDualEquiv h hU hP hr K hK hPK₂ hG hδ (B(z)) hA ℓ)) =
      smoothDualPairing ((normalizedInductionFunctor h hU).obj (B(z))).representation ℓ
        ((κ(z) A).symm s) := by
  refine (integral_eq_compactPictureDualPairing_of_eq ν h K hU hP hK hPK hν hr A z s _
    ((κ(z) A).symm s) (CompactInduction.integralDualEquiv h hU hP hr K hK hPK₂ hG hδ (B(z)) hA ℓ)
    rfl ((κᵛ(z)).symm_apply_apply _).symm).symm.trans ?_
  exact (CompactInduction.integralDualEquiv_pairing h hU hP hr K hK hPK₂ hG hδ (B(z)) hA ℓ
    ((κ(z) A).symm s)).symm

end IntegralDual

end Langlands.Plancherel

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

section Concrete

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
local notation "κS(" w ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM w π.obj
set_option hygiene false in
local notation "κSᵛ(" w ")" => normalizedDualCompactEquiv νM dM K uM pM hK fM cM rM π.obj w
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

set_option maxHeartbeats 4000000 in
/-- **The opposite map at a forward image, in compact pictures.** For continued pairs `p₊`, `p₋`
of the positive and negative factors regular at the auxiliary parameters of `x = Φ⁻¹ z` and
`x⁻¹`, with continued compact factors `P` and `Q` at `x` and `x⁻¹`: the smooth functional
`oppositeDualMap ℓ` at the forward image of the Jacquet class of `v` is the compact pairing over
`K'` of `P (κS z v)` with `δ (Q (κSᵛ z (Eᵢ ℓ)))`. -/
theorem oppositeDualMap_apply_forward (z : unitaryUnramifiedCharacters νM)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    {P : CS₊ →ₗ[ℂ] CT₊}
    (hP : cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
      K' hK' hPK' = P)
    {Q : CS₋ →ₗ[ℂ] CT₋}
    (hQ : cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
      pneg (x(z))⁻¹ hpneg K' hK' hPK' = Q)
    (v : induced z) (ℓ : SmoothDual (induced z).representation) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    (oDM(z, pneg, hpneg) ℓ).val
        (regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
          (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I'))
            v)) =
      compactPictureDualPairing dL K' hK' (Aₛ) (P (κS(zι(z)) v))
        (δ (Q (κSᵛ(zι(z)) (Eᵢ(z) ℓ)))) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  have hMN := standardLeviPoints_le_normalizer_standardOppositeUnipotentPoints hG hi hν hζ'
  have h0 := oppositeContinuedFactor_mk_eq hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z pneg
    hpneg hMN ℓ
  have h1 := oppositeContinuedFactor_mk hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z pneg
    hpneg hMN ℓ
    (regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
      (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I')) v))
  have hw := (regularForwardJacquetMap_mk hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
    v).trans (cFactorContinued_vector_pos hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z
      ppos hppos hP v).symm
  have hw' := (cFactorContinued_vector_neg hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z
    pneg hpneg hQ ℓ).symm
  refine (congrArg (fun φ : SmoothDual _ => φ.val
    (regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
      (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I'))
        v))) h0).symm.trans (h1.trans ?_)
  exact Langlands.Plancherel.integral_eq_compactPictureDualPairing_of_eq νL dL K' uL pL hK' hPK'
    cL rL (Aₛ) (σ z₁(z)) _ _ _ _ hw hw'

set_option maxHeartbeats 800000 in
/-- **The dual chart of the integral dual.** For a smooth functional `ℓ` on the normalized
induction of the twist by `z`, the compact pairing over `K` of a compact-picture section `s` with
the dual chart of the integral dual `Eᵢ ℓ` is `ℓ` at the inverse chart of `s`. -/
theorem compactPictureDualPairing_integralDual (z : unitaryUnramifiedCharacters νM)
    (ℓ : SmoothDual (induced z).representation) (s : CS₊) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    compactPictureDualPairing dM K hK π.obj s (κSᵛ(zι(z)) (Eᵢ(z) ℓ)) =
      smoothDualPairing (induced z).representation ℓ ((κS(zι(z))).symm s) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  exact Langlands.Plancherel.compactPictureDualPairing_integralDualEquiv νM dM K uM pM hK fM
    (compactFactorization_mem K fM) cM rM hGM hδM π.obj (zι(z)) (twistRep z).val.property.2 ℓ s

end Concrete

end Langlands.HarishChandraSchwartz.WeakExpansion
