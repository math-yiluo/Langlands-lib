import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryVectorPairing

/-! # The opposite map at a compact-average test functional

A compact-picture section `t` of the lower induction of the smooth dual of `π` defines a smooth
functional `lowerTestFunctional z t` on the lower induced representation `τ(z)`: through the
integral duality over `K'` and the dual compact chart, its value at `y` is the compact pairing over
`K'` of the compact chart of `y` with `δ t` (`lowerTestFunctional_apply`). At the forward image of
the Jacquet class of `v` it is the compact pairing of the continued positive compact factor at the
chart of `v` with `δ t` (`lowerTestFunctional_forward`).

If the continued compact factors satisfy the dual identity
`γ⁻¹ ⟨C₊ s, δ (C₋ b̌)⟩_{K'} = ⟨C₊ s, δ t⟩_{K'}` for every section `b̌` of the contragredient whose
pairings are `⟨s', b̌⟩_K = ⟨C₊ (E_Q s'), δ t⟩_{K'}` with `E_Q = compactFixedAverage`, then
`oppositeDualMap` sends the smooth functional `ℓ_Q(f) = w(α(mk(e_Q f)))` to a functional agreeing
with `γ w` on the forward image (`oppositeDualMap_lowerTest_of_pairing`). Here
`w = lowerTestFunctional z t`, `e_Q = Compact.averageMap` on the ambient induction, and `mk`
sends an induced vector to its Jacquet class. -/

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

section IntegralDualSymm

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
local notation "Eᵢ(" z ", " hA ")" =>
  CompactInduction.integralDualEquiv h hU hP hr K hK hPK₂ hG hδ (B(z)) hA

/-- **The functional of a compact-picture section of the contragredient.** For a compact-picture
section `a` of the smooth dual of `A`, the smooth functional on the normalized induction of the
twist by `z` that corresponds to `a` under the dual chart and the integral duality takes at `y`
the value of the compact pairing over `K` of the chart of `y` with `a`. -/
theorem smoothDualPairing_integralDualEquiv_symm (z : unramifiedCharacters ν)
    (hA : (B(z)).IsAdmissible) (a : CompactInductionPicture h K A.contragredient)
    (y : (normalizedInductionFunctor h hU).obj (B(z))) :
    smoothDualPairing ((normalizedInductionFunctor h hU).obj (B(z))).representation
        ((Eᵢ(z, hA)).symm ((κᵛ(z)).symm a)) y =
      compactPictureDualPairing h K hK A (κ(z) A y) a := by
  have e1 : Eᵢ(z, hA) ((Eᵢ(z, hA)).symm ((κᵛ(z)).symm a)) = (κᵛ(z)).symm a :=
    Representation.Equiv.apply_symm_apply _ _
  have e2 : κᵛ(z) ((κᵛ(z)).symm a) = a := LinearEquiv.apply_symm_apply _ _
  have h1 := compactPictureDualPairing_integralDualEquiv ν h K hU hP hK hPK hPK₂ hν hr hG hδ A z
    hA ((Eᵢ(z, hA)).symm ((κᵛ(z)).symm a)) (κ(z) A y)
  rw [e1, e2] at h1
  refine (congrArg (fun x => smoothDualPairing
    ((normalizedInductionFunctor h hU).obj (B(z))).representation
      ((Eᵢ(z, hA)).symm ((κᵛ(z)).symm a)) x) ((κ(z) A).symm_apply_apply y).symm).trans ?_
  exact h1.symm

end IntegralDualSymm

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

/-- **The lower test functional of a compact-picture section.** For a compact-picture section `t`
of the lower induction of the smooth dual of `π`, the smooth functional on the lower induced
representation `τ(z)` of `M'(F)` obtained from `δ t` by the inverse dual compact chart, the
inverse of the integral duality over `K'` and the pullback along `leviRationalPointHomeomorph`. -/
def lowerTestFunctional (z : unitaryUnramifiedCharacters νM) (t : CT₋) : SmoothDual τ(z) :=
  Pτ(z) ((Eₗ(z)).symm ((κTᵛ(σ z₁(z))).symm (δ t)))

set_option hygiene false in
local notation "wT(" z ", " t ")" => lowerTestFunctional hG hi hν I I' hζ n hn π K' hK' hPK' z t

/-- The lower test functional of a nonzero section is nonzero: it is the image of `t` under a
composite of linear equivalences. -/
theorem lowerTestFunctional_ne_zero (z : unitaryUnramifiedCharacters νM) (t : CT₋) (ht : t ≠ 0) :
    wT(z, t) ≠ 0 := by
  intro h
  apply ht
  have h1 : (Eₗ(z)).symm ((κTᵛ(σ z₁(z))).symm (δ t)) = 0 :=
    (LinearEquiv.map_eq_zero_iff (Pτ(z))).mp h
  have h2 : (κTᵛ(σ z₁(z))).symm (δ t) = 0 :=
    (LinearEquiv.map_eq_zero_iff (Eₗ(z)).symm.toLinearEquiv).mp h1
  have h3 : δ t = 0 := (LinearEquiv.map_eq_zero_iff (κTᵛ(σ z₁(z))).symm).mp h2
  exact (LinearEquiv.map_eq_zero_iff (δ).toLinearEquiv).mp h3

set_option maxHeartbeats 1600000 in
/-- The lower test functional of `t` takes at `y` the value of the compact pairing over `K'` of the
compact chart of `y` with `δ t`. -/
theorem lowerTestFunctional_apply (z : unitaryUnramifiedCharacters νM) (t : CT₋)
    (y : IndL(σ z₁(z))) :
    (wT(z, t)).val y = compactPictureDualPairing dL K' hK' (Aₛ) (κT(σ z₁(z)) y) (δ t) :=
  smoothDualPairing_integralDualEquiv_symm νL dL K' uL pL hK' hPK' (exists_mem_mul_of_exists hPK')
    cL rL (fun g => RationalPointFamily.rationalReductiveUnimodularity F 𝐋 hM' standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hM' χs) (Aₛ) (σ z₁(z))
    ((SmoothRep.isAdmissible_twist_iff _ _ _).mpr
      (lowerRepresentation hG hi hν I I' hζ n hn π).property.2) (δ t) y

set_option maxHeartbeats 4000000 in
/-- At the forward image of the Jacquet class of `v`, the lower test functional of `t` is the
compact pairing over `K'` of the continued positive compact factor at the chart of `v` with
`δ t`. -/
theorem lowerTestFunctional_forward (z : unitaryUnramifiedCharacters νM)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion) (t : CT₋) (v : induced z) :
    (wT(z, t)).val (α(z, ppos, hppos) (jmk(z) v)) =
      compactPictureDualPairing dL K' hK' (Aₛ)
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
          K' hK' hPK' (κS(zι(z)) v)) (δ t) := by
  have hw := (regularForwardJacquetMap_mk hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
    v).trans (cFactorContinued_vector_pos hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z
      ppos hppos rfl v).symm
  refine (congrArg (fun y => (wT(z, t)).val y) hw).trans ?_
  refine (lowerTestFunctional_apply hG hi hν I I' hζ n hn π K' hK' hPK' z t _).trans ?_
  exact congrArg (fun s => compactPictureDualPairing dL K' hK' (Aₛ) s (δ t))
    ((κT(σ z₁(z))).apply_symm_apply _)

set_option maxHeartbeats 4000000 in
/-- **The opposite map at a compact-average test functional.** Let `t` be a compact-picture
section of the lower induction of the smooth dual of `π`, `w = lowerTestFunctional z t`, and `Q` an
open compact subgroup contained in `K`. Suppose the continued compact factors `C₊` (at `x`) and `C₋` (at
`x⁻¹`) satisfy `γ⁻¹ ⟨C₊ s, δ (C₋ b̌)⟩_{K'} = ⟨C₊ s, δ t⟩_{K'}` for every `s` and every section
`b̌` of the contragredient with `⟨s', b̌⟩_K = ⟨C₊ (E_Q s'), δ t⟩_{K'}` for all `s'`, where
`E_Q = compactFixedAverage`. Put `e_Q = Compact.averageMap` on the induced representation and
write `mk` for the map to Jacquet classes. Then every smooth functional `ℓ_Q` on the induced
representation with `ℓ_Q(f) = w(α(mk(e_Q f)))` satisfies
`(oppositeDualMap ℓ_Q)(α(mk v)) = γ w(α(mk v))` for every induced vector `v`. -/
theorem oppositeDualMap_lowerTest_of_pairing (z : unitaryUnramifiedCharacters νM)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    (Q : OpenSubgroup (rationalPoints G)) (hQ : IsCompact (Q : Set (rationalPoints G)))
    (hQK : Q ≤ K) (t : CT₋)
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
            K' hK' hPK' s) (δ t))
    (ℓQ : SmoothDual (induced z).representation)
    (hℓQ : ∀ f : induced z, smoothDualPairing (induced z).representation ℓQ f =
      (wT(z, t)).val (α(z, ppos, hppos) (jmk(z)
        (Compact.averageMap (induced z).representation (induced z).isSmooth Q hQ f))))
    (v : induced z) :
    (oDM(z, pneg, hpneg) ℓQ).val (α(z, ppos, hppos) (jmk(z) v)) =
      γ * (wT(z, t)).val (α(z, ppos, hppos) (jmk(z) v)) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  have hfwd := oppositeDualMap_apply_forward hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z
    ppos hppos pneg hpneg rfl rfl v ℓQ
  have hbv : ∀ s : CS₊, compactPictureDualPairing dM K hK π.obj s (κSᵛ(zι(z)) (Eᵢ(z) ℓQ)) =
      compactPictureDualPairing dL K' hK' (Aₛ)
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
          K' hK' hPK' (compactFixedAverage dM K hK Q π.obj s)) (δ t) := by
    intro s
    refine (compactPictureDualPairing_integralDual hG hi hν I K hK hPK π z ℓQ s).trans ?_
    refine (hℓQ _).trans ?_
    refine (lowerTestFunctional_forward hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z ppos
      hppos t _).trans ?_
    exact congrArg (fun u => compactPictureDualPairing dL K' hK' (Aₛ)
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
          K' hK' hPK' u) (δ t))
      ((Langlands.Plancherel.unramifiedNormalizedInductionCompactEquiv_averageMap νM dM K uM pM
        hK fM cM rM π.obj (zι(z)) Q hQ hQK _).trans
        (congrArg (compactFixedAverage dM K hK Q π.obj) ((κS(zι(z))).apply_symm_apply s)))
  have h2 := hΓ _ hbv (κS(zι(z)) v)
  have hγ := gammaReal_complex_ne_zero (i := i) (ζ' := ζ') hG K hK
  have h3 := lowerTestFunctional_forward hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z ppos
    hppos t v
  exact hfwd.trans ((mul_inv_cancel_left₀ hγ _).symm.trans
    ((congrArg (fun c => γ * c) h2).trans (congrArg (fun c => γ * c) h3.symm)))

end Concrete

end Langlands.HarishChandraSchwartz.WeakExpansion
