import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionChainDomain
import Langlands.GroupScheme.Rational.ParabolicRootPresentationExistenceReduction
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof

/-! # The joint convergence domain of the four integrals of the test-vector chain (proof) -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

universe u uV

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviPresentations

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance chainProofAmbientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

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
  cFamilyRadicalMeasurableSpace cFamilyRadicalBorelSpace cFamilyIntersectionMeasurableSpace
  cFamilyIntersectionBorelSpace cFamilyQuotientMeasurableSpace cFamilyQuotientBorelSpace

/-! ### Presentations on a prescribed maximal split torus -/

section Presentation

variable {χ ψ ψ₀ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {Ts : CommGroupScheme (Spec (CommRingCat.of F))} {a : Ts.toGrp ⟶ parameterScheme χ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- **A presentation on the torus of another presentation.** Let `d₀` and `d` be complete
presentations of `P(ψ₀)` and `P(ψ)` on one Levi model `Z_G(χ)` and one split component `a`, with
`Z_G(ψ) = Z_G(χ)`. If `ψ = ξ ∘ i₀` for a cocharacter `ξ` of the maximal split torus `i₀` of `d₀`,
then the parabolic and Levi maps of `d` have a compatible presentation on the torus `i₀` and the
split-component factor `f₀` of `d₀`, with a generic cocharacter refining `ξ` and the face of
`ξ` (`exists_generic_standardFace_realizing`). -/
theorem exists_isCompatible_on_torus (hG : IsConnectedReductive G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (d₀ : ParabolicData χ ψ₀ Ts a) (d : ParabolicData χ ψ Ts a)
    (ξ : cocharacterLattice d₀.r.data.T)
    (hξ : CommGroupScheme.groupHom ξ ≫ d₀.r.data.i = ψ) :
    ∃ (ν₀ : cocharacterLattice d₀.r.data.T) (J : Set (characterLattice d₀.r.data.T)),
      (ParabolicRootPresentationData.mk d₀.r.data.T d₀.r.data.i ν₀ J d₀.r.data.f).IsCompatible
        d.p d.l a := by
  have hi := d₀.r.isCompatible.maximalSplit
  obtain ⟨ν₀, hν₀, hle, hstandard, hstdP, hstdM⟩ :=
    exists_generic_standardFace_realizing relativeRootNegation hG d₀.r.data.i hi ξ
  have hP : SubgroupFunctor.range d.p =
      Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ d₀.r.data.i) := by
    rw [hξ]
    exact d.realizes.parabolic
  have hM : SubgroupFunctor.range (d.l ≫ d.p) =
      Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ d₀.r.data.i) := by
    rw [hξ, hψ]
    exact d.realizes.levi
  have hfactor : CommGroupScheme.groupHom d₀.r.data.f ≫ d₀.r.data.i = a ≫ d.l ≫ d.p := by
    rw [d₀.r.isCompatible.factor_comp, d₀.levi_comp, d.levi_comp]
  exact ⟨ν₀, simpleRootFace d₀.r.data.i ν₀ ξ,
    { parabolic := d.r.isCompatible.parabolic
      levi := d.r.isCompatible.levi
      splitComponent := d.r.isCompatible.splitComponent
      maximalSplit := hi
      generic := hν₀
      subset_simpleRoots := simpleRootFace_subset d₀.r.data.i ν₀ ξ
      parabolic_eq := hP.trans hstdP.symm
      levi_eq := hM.trans hstdM.symm
      factor_comp := hfactor
      minimal := genericMinimalParabolic F G hG d₀.r.data.T d₀.r.data.i hi ν₀ hν₀
      minimal_le := hle.trans hP.ge
      realization := ⟨ξ, hstandard, hP, hM⟩ }⟩

/-- **The complete presentation `d` re-presented on the torus of `d₀`.** The parabolic, Levi and
radical maps of `d` are kept; its root presentation is replaced by one with the maximal split
torus `i₀` and the split-component factor `f₀` of `d₀`. -/
def parabolicDataOnTorus (d₀ : ParabolicData χ ψ₀ Ts a) (d : ParabolicData χ ψ Ts a)
    (ν₀ : cocharacterLattice d₀.r.data.T) (J : Set (characterLattice d₀.r.data.T))
    (h : (ParabolicRootPresentationData.mk d₀.r.data.T d₀.r.data.i ν₀ J d₀.r.data.f).IsCompatible
      d.p d.l a) :
    ParabolicData χ ψ Ts a :=
  { d with r := ⟨_, h⟩ }

/-- **The Weyl-induced form of a presentation**: the bilinear form on the real character space
of the split component that the threshold regions of `d` use, built from the maximal split
torus `d.r.data.i` and the split-component factor `d.r.data.f`. -/
abbrev presentationForm (d : ParabolicData χ ψ Ts a)
    [inst : Fintype (relativeWeylGroup d.r.data.i)] :
    LinearMap.BilinForm ℝ (RealTorusSpace.Vstar Ts) :=
  haveI : Mono d.r.data.i.hom.hom.left := d.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  haveI : Mono (CommGroupScheme.groupHom d.r.data.f).hom.hom.left := by
    let := d.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d.r.isCompatible.levi.isClosedSubgroup.mono
    let := d.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d.l ≫ d.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d.l.hom.hom.left ≫ d.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d.r.isCompatible.factor_comp)
  weylInducedCharacterForm d.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d.r.isCompatible.maximalSplit.isSplitSubtorus.1 d.r.data.f d.r.data.i

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- The presentation `d` re-presented on the torus of `d₀` has the Weyl-induced form of `d₀`:
both forms are built from the maximal split torus and the split-component factor of `d₀`. -/
theorem presentationForm_parabolicDataOnTorus (d₀ : ParabolicData χ ψ₀ Ts a)
    (d : ParabolicData χ ψ Ts a) (ν₀ : cocharacterLattice d₀.r.data.T)
    (J : Set (characterLattice d₀.r.data.T))
    (h : (ParabolicRootPresentationData.mk d₀.r.data.T d₀.r.data.i ν₀ J d₀.r.data.f).IsCompatible
      d.p d.l a)
    [inst₀ : Fintype (relativeWeylGroup d₀.r.data.i)]
    [inst : Fintype (relativeWeylGroup (parabolicDataOnTorus d₀ d ν₀ J h).r.data.i)] :
    presentationForm (parabolicDataOnTorus d₀ d ν₀ J h) = presentationForm d₀ := by
  obtain rfl : inst = inst₀ := Subsingleton.elim _ _
  rfl

end Presentation

/-! ### A common point of the four regions -/

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψpos" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψneg" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i

section Regions

variable {Ts : CommGroupScheme (Spec (CommRingCat.of F))} {a : Ts.toGrp ⟶ parameterScheme θs}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hζ' hn in
/-- **The sign relation for the reverse integral.** A root of the split component of `s·M` that
is positive for `P_s` and negative for `s·P` is negative for `P̃_s`: its negative is positive for
`s·P` and negative for `P_s`, hence positive for `P̃_s` (`sign_relation`). -/
theorem sign_relation_reverse (ha : IsSplitComponent a)
    (dθ : ParabolicData θs θs Ts a) (dp : ParabolicData θs ψpos Ts a)
    (dm : ParabolicData θs ψneg Ts a)
    (α : characterLattice Ts) (hα : α ∈ relativeRoots (a ≫ dθ.l ≫ dθ.p))
    (h1 : 0 < latticePairing Ts α dp.r.splitComponentCocharacter)
    (h2 : latticePairing Ts α dθ.r.splitComponentCocharacter < 0) :
    latticePairing Ts α dm.r.splitComponentCocharacter < 0 := by
  have := hG.smooth
  let : Mono dθ.r.data.i.hom.hom.left := dθ.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  have hneg := parabolic_neg_mem_relativeRoots dθ.r
    (relativeRootSystem F G hG dθ.r.data.T dθ.r.data.i dθ.r.isCompatible.maximalSplit) ha.1.1.1
    dθ.r.isCompatible.maximalSplit.isSplitSubtorus.1 hα
  have h := sign_relation hG hi hν I I' hζ hζ' n hn ha dθ dp dm (-α) hneg
    (by simpa only [map_neg, LinearMap.neg_apply, Left.neg_pos_iff] using h2)
    (by simpa only [map_neg, LinearMap.neg_apply, Left.neg_neg_iff] using h1)
  simpa only [map_neg, LinearMap.neg_apply, Left.neg_pos_iff] using h

include hG hi hν hζ hζ' hn in
/-- **A common point of the four convergence regions.** For presentations of `s·P`, `P_s` and
`P̃_s` on one split component, such that the presentations of `s·P` and `P_s` have the same
Weyl-induced form, and any four thresholds, there is an unramified parameter `w` of `Z_G(θ_s)`
such that `w` lies in the strict region of `J_{P_s|s·P}` and `w⁻¹` in the strict regions of
`J_{P̃_s|s·P}`, `J_{s·P|P_s}` and `J_{P̃_s|P_s}`. -/
theorem exists_chain_region_point (ha : IsSplitComponent a)
    (dθ : ParabolicData θs θs Ts a) (dp : ParabolicData θs ψpos Ts a)
    (dm : ParabolicData θs ψneg Ts a)
    (op : OppositeData
      (CommGroupScheme.groupHom (-dp.r.splitComponentCocharacter) ≫ a ≫ dp.l ≫ dp.p))
    (om : OppositeData
      (CommGroupScheme.groupHom (-dm.r.splitComponentCocharacter) ≫ a ≫ dm.l ≫ dm.p))
    (oθ : OppositeData
      (CommGroupScheme.groupHom (-dθ.r.splitComponentCocharacter) ≫ a ≫ dθ.l ≫ dθ.p))
    [Fintype (relativeWeylGroup dθ.r.data.i)] [Fintype (relativeWeylGroup dp.r.data.i)]
    (hB : presentationForm dp = presentationForm dθ) (R₁ R₂ R₃ R₄ : ℝ) :
    ∃ w : unramifiedCharacters (normCharacters θs),
      w ∈ parabolicUnramifiedIntertwiningRegion dθ.r (presentationForm dθ) dθ.n op.q op.v R₁ ∧
      w⁻¹ ∈ parabolicUnramifiedIntertwiningRegion dθ.r (presentationForm dθ) dθ.n om.q om.v R₂ ∧
      w⁻¹ ∈ parabolicUnramifiedIntertwiningRegion dp.r (presentationForm dp) dp.n oθ.q oθ.v R₃ ∧
      w⁻¹ ∈ parabolicUnramifiedIntertwiningRegion dp.r (presentationForm dp) dp.n om.q om.v R₄ := by
  have := hG.smooth
  have hA : IsSplitTorus Ts.toGrp := dθ.r.isCompatible.splitComponent.1.isSplitSubtorus.1
  have hBn : (presentationForm dθ).Nondegenerate := by
    let : Mono dθ.r.data.i.hom.hom.left := dθ.r.isCompatible.maximalSplit.isSplitSubtorus.mono
    let : Mono (CommGroupScheme.groupHom dθ.r.data.f).hom.hom.left := by
      let := dθ.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
      let := dθ.r.isCompatible.levi.isClosedSubgroup.mono
      let := dθ.r.isCompatible.parabolic.isClosedSubgroup.mono
      have : Mono (a ≫ dθ.l ≫ dθ.p).hom.hom.left := by
        change Mono (a.hom.hom.left ≫ dθ.l.hom.hom.left ≫ dθ.p.hom.hom.left)
        infer_instance
      exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) dθ.r.isCompatible.factor_comp)
    exact weylInducedCharacterForm_nondegenerate _ _ _ _
  obtain ⟨x, hx⟩ := rootThresholdRegion_nonempty_of_positivePairing hA (presentationForm dθ) hBn
    {β | 0 < latticePairing Ts β dm.r.splitComponentCocharacter}
    dm.r.splitComponentCocharacter (fun β hβ => hβ) (max (max R₁ R₂) (max R₃ R₄))
  obtain ⟨psi, hpsi⟩ := exists_positiveImageCharacter_extension_of_injective hA a
    (rationalValuationImageMap_injective a dθ.r.isCompatible.levi.isConnectedReductive
      dθ.r.isCompatible.splitComponent) x
  let w := rationalCanonicalImageUnramifiedContinuousEquiv (parameterScheme θs)
    (rationalImagePositiveCharacter (parameterScheme θs) psi)
  have hre : SplitTorus.normalizedRealPart hA (w.val.toMonoidHom.comp (rationalPoints.map a)) =
      x := by
    change SplitTorus.normalizedRealPart hA
      ((rationalImageCharacterPullback (parameterScheme θs)
        (rationalImagePositiveCharacter (parameterScheme θs) psi)).comp (rationalPoints.map a)) = x
    rw [hpsi, SplitTorus.normalizedRealPart_positiveCharacter]
  have hre' : SplitTorus.normalizedRealPart hA ((w⁻¹).val.toMonoidHom.comp (rationalPoints.map a)) =
      -x := by
    rw [← hre, ← SplitTorus.normalizedRealPart_inv]
    rfl
  have hxpos : ∀ α : characterLattice Ts, 0 < latticePairing Ts α dm.r.splitComponentCocharacter →
      max (max R₁ R₂) (max R₃ R₄) < presentationForm dθ x ((1 : ℝ) ⊗ₜ[ℤ] α) :=
    fun α hα => hx α hα
  have hxneg : ∀ α : characterLattice Ts, latticePairing Ts α dm.r.splitComponentCocharacter < 0 →
      max (max R₁ R₂) (max R₃ R₄) < presentationForm dθ (-x) ((1 : ℝ) ⊗ₜ[ℤ] α) := by
    intro α hα
    have h := hx (-α) (by
      change 0 < latticePairing Ts (-α) dm.r.splitComponentCocharacter
      simpa only [map_neg, LinearMap.neg_apply, Left.neg_pos_iff] using hα)
    rw [TensorProduct.tmul_neg, map_neg] at h
    rw [map_neg, LinearMap.neg_apply]
    exact h
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [mem_parabolicUnramifiedIntertwiningRegion dθ.r dp.r (dθ.levi_comp.trans dp.levi_comp.symm)
      dθ.radical op.represented op.radical]
    intro α hα h1 h2
    rw [hre]
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
      (hxpos α (sign_relation hG hi hν I I' hζ hζ' n hn ha dθ dp dm α hα h1 h2))
  · rw [mem_parabolicUnramifiedIntertwiningRegion dθ.r dm.r (dθ.levi_comp.trans dm.levi_comp.symm)
      dθ.radical om.represented om.radical]
    intro α _ _ h2
    rw [hre']
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (hxneg α h2)
  · rw [hB, mem_parabolicUnramifiedIntertwiningRegion dp.r dθ.r
      (dp.levi_comp.trans dθ.levi_comp.symm) dp.radical oθ.represented oθ.radical]
    intro α hα h1 h2
    rw [hre']
    have hα' : α ∈ relativeRoots (a ≫ dθ.l ≫ dθ.p) := by
      rw [dθ.levi_comp, ← dp.levi_comp]
      exact hα
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
      (hxneg α (sign_relation_reverse hG hi hν I I' hζ hζ' n hn ha dθ dp dm α hα' h1 h2))
  · rw [hB, mem_parabolicUnramifiedIntertwiningRegion dp.r dm.r
      (dp.levi_comp.trans dm.levi_comp.symm) dp.radical om.represented om.radical]
    intro α _ _ h2
    rw [hre']
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (hxneg α h2)

end Regions

/-! ### The convergence domain of the chain -/

section Final

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

include hG hi hν hζ hζ' hn in
/-- **The convergence domain of the chain from presentations.** For presentations of `s·P`,
`P_s` and `P̃_s` on one split component of the centralizer scheme of `θ_s`, such that the
presentations of `s·P` and `P_s` have the same Weyl-induced form, admissible unitarizable `A`,
`A'`, and `G(F) = (s·P)(F) K = P_s(F) K`, the convergence domain of the chain has nonempty
interior. Each of the four full domains contains a strict region of some threshold
(`exists_threshold_mem_pairFullDomainRegion_of_data`); the first region intersected with the
preimage under `w ↦ w⁻¹` of the intersection of the other three is open and nonempty
(`exists_chain_region_point`). -/
theorem chainDomain_interior_nonempty_of_data
    {Ts : CommGroupScheme (Spec (CommRingCat.of F))} {a : Ts.toGrp ⟶ parameterScheme θs}
    (ha : IsSplitComponent a)
    (hpos : Dynamic.centralizer ψpos = Dynamic.centralizer θs)
    (hneg : Dynamic.centralizer ψneg = Dynamic.centralizer θs)
    (dθ : ParabolicData θs θs Ts a) (dp : ParabolicData θs ψpos Ts a)
    (dm : ParabolicData θs ψneg Ts a)
    (op : OppositeData
      (CommGroupScheme.groupHom (-dp.r.splitComponentCocharacter) ≫ a ≫ dp.l ≫ dp.p))
    (om : OppositeData
      (CommGroupScheme.groupHom (-dm.r.splitComponentCocharacter) ≫ a ≫ dm.l ≫ dm.p))
    (oθ : OppositeData
      (CommGroupScheme.groupHom (-dθ.r.splitComponentCocharacter) ≫ a ≫ dθ.l ≫ dθ.p))
    [instθ : Fintype (relativeWeylGroup dθ.r.data.i)]
    [instp : Fintype (relativeWeylGroup dp.r.data.i)]
    (hB : presentationForm dp = presentationForm dθ)
    (A A' : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi θs))
    (hadm : A.IsAdmissible) (hunit : IsUnitarizable A.representation)
    (hadm' : A'.IsAdmissible) (hunit' : IsUnitarizable A'.representation)
    (hθK : ∀ g : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic θs,
      ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G))
    (hpK : ∀ g : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ψpos,
      ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G)) :
    (interior (chainDomain hG hi hν I I' hζ hζ' n hn K hK A A')).Nonempty := by
  have := hG.smooth
  obtain ⟨R₁, h₁⟩ := ActualCommonLeviV3.exists_threshold_mem_pairFullDomainRegion_of_data
    θs hG K hK θs rfl hθK ψpos hpos A dθ dp op hadm hunit
  obtain ⟨R₂, h₂⟩ := ActualCommonLeviV3.exists_threshold_mem_pairFullDomainRegion_of_data
    θs hG K hK θs rfl hθK ψneg hneg A' dθ dm om hadm' hunit'
  obtain ⟨R₃, h₃⟩ := ActualCommonLeviV3.exists_threshold_mem_pairFullDomainRegion_of_data
    θs hG K hK ψpos hpos hpK θs rfl A' dp dθ oθ hadm' hunit'
  obtain ⟨R₄, h₄⟩ := ActualCommonLeviV3.exists_threshold_mem_pairFullDomainRegion_of_data
    θs hG K hK ψpos hpos hpK ψneg hneg A' dp dm om hadm' hunit'
  obtain ⟨w₀, hw₁, hw₂, hw₃, hw₄⟩ :=
    exists_chain_region_point hG hi hν I I' hζ hζ' n hn ha dθ dp dm op om oθ hB R₁ R₂ R₃ R₄
  have hV := (isOpen_parabolicUnramifiedIntertwiningRegion dθ.r (presentationForm dθ) dθ.n
      op.q op.v R₁).inter
    (((isOpen_parabolicUnramifiedIntertwiningRegion dθ.r (presentationForm dθ) dθ.n
      om.q om.v R₂).inter
      ((isOpen_parabolicUnramifiedIntertwiningRegion dp.r (presentationForm dp) dp.n
        oθ.q oθ.v R₃).inter
        (isOpen_parabolicUnramifiedIntertwiningRegion dp.r (presentationForm dp) dp.n
          om.q om.v R₄))).preimage continuous_inv)
  refine ⟨w₀, mem_interior.mpr ⟨_, ?_, hV, ⟨hw₁, hw₂, hw₃, hw₄⟩⟩⟩
  rintro w ⟨hw₁, hw₂, hw₃, hw₄⟩
  exact ⟨h₁ w hw₁, h₂ _ hw₂, h₃ _ hw₃, h₄ _ hw₄⟩

include hG hi hν hζ hζ' hn in
/-- **The test-vector chain converges on a nonempty open set**
(`ChainDomainInteriorNonemptyStatement`). Choose a split component `a` of the centralizer scheme
of `θ_s` and presentations `dθ`, `dp₀`, `dm` of `s·P`, `P_s`, `P̃_s` on it. The cocharacter
`ψ₊ = N ζ' + θ_s` lifts through `a` to the cocharacter `N ζ'_T + θ_T` of the split component, whose
image under the split-component factor of `dθ` is a cocharacter `ξ` of the maximal split torus of
`dθ` with `ξ ∘ i = ψ₊`. Re-presenting `P_s` on that torus (`parabolicDataOnTorus`) gives a
presentation `dp` whose Weyl-induced form is that of `dθ` by definition, and
`chainDomain_interior_nonempty_of_data` applies. -/
theorem chainDomainInteriorNonempty :
    ChainDomainInteriorNonemptyStatement.{u, uV} hG hi hν I I' hζ hζ' n hn K hK := by
  intro A A' hadm hunit hadm' hunit' hθK hpK
  have := hG.smooth
  obtain ⟨Ts, a, ha⟩ := (splitComponentStatement F (parameterScheme θs)
    (parameterScheme_isConnectedReductive θs hG)).1
  have hpos : Dynamic.centralizer ψpos = Dynamic.centralizer θs :=
    centralizer_auxiliary hG hi hν I I' hζ n hn ζ' (outerCentralizer_pos hG hi hν I' hζ')
  have hneg : Dynamic.centralizer ψneg = Dynamic.centralizer θs :=
    centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') (outerCentralizer_neg hG hi hν I' hζ')
  have dθ := DynamicCommonLeviPresentations.parabolicData θs θs hG rfl Ts a ha
  have dp₀ := DynamicCommonLeviPresentations.parabolicData θs ψpos hG hpos Ts a ha
  have dm := DynamicCommonLeviPresentations.parabolicData θs ψneg hG hneg Ts a ha
  obtain ⟨θT, hθT⟩ :=
    exists_splitComponent_cocharacter n a ha (conjugatedCocharacter i ζ n) le_rfl
  have hζle : Dynamic.centralizer θs ≤ Dynamic.centralizer (CommGroupScheme.groupHom ζ' ≫ i) := by
    rw [(conjugatedCocharacter_dynamic i ν (rootSet i ν I) hG hi hν (rootSet_subset i ν I) ζ hζ
      n).2.1, outerCentralizer_pos hG hi hν I' hζ']
    exact hn
  obtain ⟨ζT, hζT⟩ := exists_splitComponent_cocharacter n a ha ζ' hζle
  let ξ : cocharacterLattice dθ.r.data.T :=
    ((auxiliaryMultiplicity i ζ' (conjugatedCocharacter i ζ n) : ℤ) • ζT + θT) ≫ dθ.r.data.f
  have hξ : CommGroupScheme.groupHom ξ ≫ dθ.r.data.i = ψpos := by
    change (CommGroupScheme.groupHom _ ≫ CommGroupScheme.groupHom dθ.r.data.f) ≫
      dθ.r.data.i = _
    rw [Category.assoc, dθ.r.isCompatible.factor_comp, dθ.levi_comp]
    exact groupHom_auxiliary_comp n a ζ' _ θT ζT hθT hζT
  obtain ⟨ν₀, J, hc⟩ := exists_isCompatible_on_torus hG hpos dθ dp₀ ξ hξ
  have : Finite (relativeWeylGroup dθ.r.data.i) :=
    hG.finite_relativeWeylGroup dθ.r.data.i dθ.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup dθ.r.data.i) := Fintype.ofFinite _
  let dp := parabolicDataOnTorus dθ dp₀ ν₀ J hc
  have : Finite (relativeWeylGroup dp.r.data.i) :=
    hG.finite_relativeWeylGroup dp.r.data.i dp.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup dp.r.data.i) := Fintype.ofFinite _
  exact chainDomain_interior_nonempty_of_data hG hi hν I I' hζ hζ' n hn K hK ha hpos hneg dθ dp dm
    (oppositeData hG _) (oppositeData hG _) (oppositeData hG _)
    (presentationForm_parabolicDataOnTorus dθ dp₀ ν₀ J hc) A A' hadm hunit hadm' hunit' hθK hpK

end Final

end Langlands.HarishChandraSchwartz.WeakExpansion
