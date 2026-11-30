import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorJacquet
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorContinuation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueTensor
import Langlands.Representation.Plancherel.DenseOpenUnitaryParameters
import Langlands.Representation.Plancherel.StandardLeviCharacterMeasure
import Langlands.Representation.Plancherel.DynamicOppositeContragredientScalarReduction

/-! # Continued signed c-factors regular on a dense set of unitary twists -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance]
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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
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

local instance cFactorRegularPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

section Factor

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
local notation "E" => (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "par" => rationalUnramifiedParameterHomeomorph E
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ)

/-- **Regularity of one continued c-factor at a parameter.** Some continued pair of the
auxiliary standard integral of the factor (the pair used by `cFactorContinuedIntertwiner`) is
regular at the auxiliary parameter `par z` of `z`. -/
def FactorRegularAt (z : X) : Prop :=
  ∃ p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)), par z ∈ p.regularRegion

variable (hCST : CentralSplitTorusCharacterStatement.{u})

set_option hygiene false in
local notation "hsq" => squaredModulus_of_centralSplitTorusCharacter ψ i (conjugatedCocharacter i ζ n)
  hθψ (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) rfl hCST hG hi
set_option hygiene false in
local notation "Dα" => cFactorConvergenceRegion hG hi hν I I' hζ n hn α hα K hK B

set_option maxHeartbeats 1200000 in
/-- The continued pair of the factor with starting region the auxiliary image `par '' U` of a
nonempty open subset `U` of the convergence region. Its presentation is the continuation data
(of type `PairContinuation`) in the first projection of `pairContinuationWithPolesOfOpenSubset`;
the denominator of this continuation does not vanish on the starting region. The factored pole
presentation in the second projection is not used. -/
def factorContinuedPair {Tc : CommGroupScheme (Spec (CommRingCat.of F))} (sc : Tc.toGrp ⟶ M₀)
    (hsc : IsSplitComponent sc) (hiB : B.IsIrreducible) (hB : B.IsAdmissible) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hUD : U ⊆ Dα) :
    ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)) :=
  let e := conjugationEquiv (n : rationalPoints G) (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα)
  have hiA : (Bconj(B)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff B.representation e).mpr hiB
  have hA : (Bconj(B)).IsAdmissible := isAdmissible_comp_continuousMulEquiv B.representation e hB
  have hVJ : par '' U ⊆ pairFullDomainRegion ψ K hK θs hθψ ψ (Bconj(B)) :=
    Set.image_subset_iff.mpr (hUD.trans
      (cFactorConvergenceRegion_eq hG hi hν I I' hζ n hn α hα K hK B).subset)
  have hVo : IsOpen (par '' U) := (par).isOpenMap _ hU
  have hVn : (par '' U).Nonempty := hne.image _
  { modulus := hsq
    region := par '' U
    isOpen_region := hVo
    nonempty_region := hVn
    converges := hVJ
    presentation := (pairContinuationWithPolesOfOpenSubset ψ hG (hsc.comp_iso E) K hK
      ⟨θs, hθψ⟩ ⟨ψ, rfl⟩ f₀ f₁ hsq (Bconj(B)) hiA hA hVJ hVo hVn).1 }

include hCST in
/-- **A nonzero regular function controlling the regularity of one factor.** If the factor
converges on a nonempty open set, there is a nonzero regular function `b` on the unramified
characters of `M` such that the factor is regular wherever `b` does not vanish. The function is
the denominator of the continuation of `factorContinuedPair`, transported to the scheme Levi; it
is nonzero because its evaluation is nonzero at each point of the nonempty starting region. -/
theorem exists_factorRegularAt_of_ne_zero {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc) (hiB : B.IsIrreducible)
    (hB : B.IsAdmissible) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (hUD : U ⊆ Dα) :
    ∃ b : unramifiedRegularFunctions ν₀, b ≠ 0 ∧
      ∀ z : X, b.val z ≠ 0 → FactorRegularAt hG hi hν I I' hζ n hn α hα K hK hPK B z := by
  let p := factorContinuedPair hG hi hν I I' hζ n hn α hα K hK hPK B hCST sc hsc hiB hB hU hne hUD
  let d := p.presentation.denominator
  have hd : d ≠ 0 := UnramifiedOperatorFamily.RationalOperatorContinuationData.denominator_ne_zero
    p.presentation p.nonempty_region
  refine ⟨(rationalUnramifiedRegularFunctionsEquiv E).symm d, ?_, fun z hz => ⟨p, ?_⟩⟩
  · intro h0
    apply hd
    have h1 := congrArg (rationalUnramifiedRegularFunctionsEquiv E) h0
    rwa [AlgEquiv.apply_symm_apply, map_zero] at h1
  · have h := hz
    rw [rationalUnramifiedRegularFunctionsEquiv_symm_val] at h
    exact h

end Factor

section Signed

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))

set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph eM ν₀
set_option hygiene false in
local notation "eU" => standardLeviUnitaryCharacterHomeomorph (i := i) (ν := ν) I
set_option hygiene false in
local notation "uM" => unitaryToUnramified M₀
set_option hygiene false in
local notation "D" => cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj
set_option hygiene false in
local notation "Ω" => (Φ ⁻¹' interior D : Set X)
set_option hygiene false in
local notation "Ωᵛ" => (Inv.inv ⁻¹' Ω : Set X)
set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "D₊" => cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' α₊ K hK π.obj
set_option hygiene false in
local notation "D₋" => cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') α₋ K hK π.obj.contragredient

include hG hi hν in
/-- The transported interior of the joint domain lies in the convergence region of the
positive factor. -/
theorem cFactorInterior_subset_pos : Ω ⊆ D₊ :=
  fun _ hx => (interior_subset hx).1

/-- The inverse of the transported interior lies in the convergence region of the negative
factor. -/
theorem cFactorInterior_subset_neg : Ωᵛ ⊆ D₋ := by
  intro x hx
  have h := cFactorDualConvergence hG hi hν I I' hζ hζ' n hn K hK π.obj
    x⁻¹ (interior_subset hx)
  simpa only [inv_inv] using h

set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)

/-- **Regularity of both continued signed c-factors at a unitary twist.** For the unitary
twist `z` with ambient parameter `x = Φ⁻¹ z`, the positive factor (cocharacter `ζ'`, inducing
representation `π`) is regular at `x` and the negative factor (cocharacter `-ζ'`, inducing
representation the smooth dual of `π`) is regular at `x⁻¹`. -/
def CFactorRegularAt (z : unitaryUnramifiedCharacters νM) : Prop :=
  FactorRegularAt hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj x(z) ∧
    FactorRegularAt hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient x(z)⁻¹

omit [LocallyOfFiniteType G.X.hom] in
/-- The ambient parameter of a unitary twist is the unitary character of the scheme Levi
corresponding to it. -/
theorem cFactorRegularParameter_eq (z : unitaryUnramifiedCharacters νM) :
    x(z) = uM ((eU).symm z) := by
  apply (Φ).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro b
  have h : ((eU) ((eU).symm z)).val b = ((eU).symm z).val ((eM).symm b) :=
    unitaryUnramifiedCharactersHomeomorph_apply eM ν₀ ((eU).symm z) b
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [unramifiedCharactersHomeomorph_apply]
  exact h

variable (hCST : CentralSplitTorusCharacterStatement.{u})

include hCST in
set_option maxHeartbeats 900000 in
/-- **A dense open regular locus for one Weyl index.** If the joint convergence domain has
nonempty interior, the ambient parameters at which both signed factors are regular contain a
dense open set of the kind `IsDenseOpenUnitaryRegion`. -/
theorem exists_cFactorRegularLocus {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc) (hint : (interior D).Nonempty) :
    ∃ S : Set X, IsDenseOpenUnitaryRegion M₀ S ∧
      ∀ z : unitaryUnramifiedCharacters νM, uM ((eU).symm z) ∈ S →
        CFactorRegularAt hG hi hν I I' hζ hζ' n hn K hK hPK π z := by
  have hcof := compactOpenCofinal_of_isClosed (isClosed_standardLeviPoints i ν (rootSet i ν I))
  have hadm : π.obj.contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof π.obj).mpr π.property.2
  have hirr : π.obj.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof π.obj π.property.2).mpr π.property.1
  have hopen : IsOpen Ω := isOpen_interior.preimage (Φ).continuous
  have hopenDual : IsOpen Ωᵛ := hopen.preimage continuous_inv
  obtain ⟨y, hy⟩ := hint
  have hx : (Φ).symm y ∈ Ω := by
    change (Φ) ((Φ).symm y) ∈ interior D
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hy
  have hxDual : ((Φ).symm y)⁻¹ ∈ Ωᵛ := by
    change ((Φ).symm y)⁻¹⁻¹ ∈ Ω
    rw [inv_inv]
    exact hx
  obtain ⟨bp, hbp, hp⟩ := exists_factorRegularAt_of_ne_zero hG hi hν I I' hζ n hn ζ' α₊ K hK hPK
    π.obj hCST sc hs π.property.1 π.property.2 hopen ⟨_, hx⟩
    (cFactorInterior_subset_pos hG hi hν I I' hζ hζ' n hn K hK π)
  obtain ⟨bm, hbm, hm⟩ := exists_factorRegularAt_of_ne_zero hG hi hν I I' hζ n hn (-ζ') α₋ K hK
    hPK π.obj.contragredient hCST sc hs hirr hadm hopenDual ⟨_, hxDual⟩
    (cFactorInterior_subset_neg hG hi hν I I' hζ hζ' n hn K hK π)
  have hL := lowerAmbient_isConnectedReductive hG hi hν I
  refine ⟨{y | bp.val y ≠ 0} ∩ {y | (unramifiedRegularInversion ν₀ bm).val y ≠ 0},
    (isDenseOpenUnitaryRegion_nonzero M₀ hL bp hbp).inter M₀
      (isDenseOpenUnitaryRegion_nonzero M₀ hL _ (unramifiedRegularInversion_ne_zero ν₀ hbm)),
    fun z hz => ?_⟩
  have hxz := cFactorRegularParameter_eq I z
  refine ⟨hp _ ?_, hm _ ?_⟩
  · rw [hxz]
    exact hz.1
  · rw [hxz]
    exact hz.2

include hCST in
/-- **Regularity on a dense open set of unitary twists.** If the joint convergence domain has
nonempty interior, the unitary twists at which both signed factors are regular contain a dense
open subset. -/
theorem exists_dense_cFactorRegularAt {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc) (hint : (interior D).Nonempty) :
    ∃ U : Set (unitaryUnramifiedCharacters νM), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, CFactorRegularAt hG hi hν I I' hζ hζ' n hn K hK hPK π z := by
  obtain ⟨S, hS, hreg⟩ := exists_cFactorRegularLocus hG hi hν I I' hζ hζ' n hn K hK hPK π hCST
    sc hs hint
  have hc : Continuous uM := continuous_subtype_val.subtype_mk (fun z => z.property.1)
  exact ⟨(eU).symm ⁻¹' (uM ⁻¹' S), (hS.isOpen.preimage hc).preimage (eU).symm.continuous,
    hS.unitary_dense.preimage (eU).symm.isOpenMap, fun z hz => hreg z hz⟩

include hCST in
/-- **Regularity of every Weyl index on one dense open set.** If for every Weyl index `s` the
joint convergence domain of `s` has nonempty interior, one dense open set of unitary twists
consists of points at which, for every `s`, both signed factors of `s` are regular. -/
theorem exists_dense_cFactorRegularAt_forall
    (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
    {Tc : CommGroupScheme (Spec (CommRingCat.of F))} (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc)
    (hint : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
      (interior (cDomain hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hK π.obj)).Nonempty) :
    ∃ U : Set (unitaryUnramifiedCharacters νM), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, ∀ s, CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hK
        hPK π z := by
  classical
  let : Fintype (WeylIndex i ν (rootSet i ν I) (rootSet i ν I')) :=
    @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I) (rootSet i ν I') hG hi)
  choose S hS hreg using fun s => exists_cFactorRegularLocus hG hi hν I I' hζ hζ' (R.normalizer s)
    (R.levi_le s) K hK hPK π hCST sc hs (hint s)
  have hd := isDenseOpenUnitaryRegion_biInter M₀ Finset.univ S fun s _ => hS s
  have hc : Continuous uM := continuous_subtype_val.subtype_mk (fun z => z.property.1)
  exact ⟨(eU).symm ⁻¹' (uM ⁻¹' ⋂ s ∈ Finset.univ, S s),
    (hd.isOpen.preimage hc).preimage (eU).symm.continuous,
    hd.unitary_dense.preimage (eU).symm.isOpenMap,
    fun z hz s => hreg s z (Set.mem_iInter₂.mp hz s (Finset.mem_univ s))⟩

end Signed

end Langlands.HarishChandraSchwartz.WeakExpansion
