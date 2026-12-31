import Langlands.Representation.Plancherel.ActualCommonLeviV3SquareIntegrableData
import Langlands.Representation.Plancherel.ActualCommonLeviCompactNorm
import Langlands.Representation.Plancherel.RationalUnitaryOperatorCancellation

/-! # Uniform inverse estimates for irreducible unitary inducing representations -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Renard.AlgebraicFamily Renard.AlgebraicFamily.UnramifiedPolynomialWitness
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.UnramifiedOperatorFamily

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0,u,v} ℂ (levi χ))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K, g = p.val * k.val)
  (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)

local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
local notation "d₀" => commonDecomposition χ ψ hψ
local notation "d₁" => commonDecomposition χ ψ' hψ'
local notation "U₀" => radical_isClosed ψ
local notation "U₁" => radical_isClosed ψ'

include hG in
private theorem irreducibility_factor (hi : A.IsIrreducible) (ha : A.IsAdmissible)
    (hu : IsUnitarizable A.representation) :
    ∃ b : Rχ, b ≠ 0 ∧ ∀ z : Xu, b.val (unitaryParameter χ z) ≠ 0 →
      ((normalizedInductionFunctor d₀ U₀).obj (twistObject χ (unitaryParameter χ z) A)).IsIrreducible := by
  have := hG.smooth
  obtain ⟨T,a,haT⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  let d := DynamicCommonLeviPresentations.parabolicData χ ψ hG hψ T a haT
  have hp := d.r.isCompatible.parabolic
  have hl := d.r.isCompatible.levi
  have hmul := d.r.isIso_subgroupMultiplication_of_radical d.radical
  let ρ := SmoothRep.pullback (parameterHomeomorph χ) A
  have hρ : ρ.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff _ A).mpr hi
  have hadm : ρ.IsAdmissible := isAdmissible_comp_continuousMulEquiv A.representation
    (parameterHomeomorph χ) ha
  have hunit : IsUnitarizable ρ.representation := hu.comp (parameterHomeomorph χ).toMonoidHom
  obtain ⟨f,hf,hirr⟩ := exists_generic_leviInduction_isIrreducible_of_unitary.{u,v} F G hG
    d.P (parameterScheme χ) d.U d.p d.l d.n hp hl d.radical hmul T a haT ρ hρ hadm hunit
  have hM := hl.isConnectedReductive
  let b : Rχ := rationalCanonicalUnramifiedLaurentAlgebraEquiv (parameterScheme χ) hM
    (polynomialToLaurent _ f)
  have hmem (z : unramifiedCharacters (normCharacters χ)) :
      z ∈ rationalUnramifiedPrincipalOpen (parameterScheme χ) hM f ↔ b.val z ≠ 0 := by
    rw [mem_rationalUnramifiedPrincipalOpen]
    dsimp only [b]
    rw [canonicalLaurent_eval,polynomialToLaurent_eval]
  refine ⟨b,?_,fun z hz => ?_⟩
  · obtain ⟨w,hw⟩ := (dense_rationalUnramifiedPrincipalOpen (parameterScheme χ) hM f hf).nonempty
    intro he
    exact (hmem w).mp hw (congrArg (fun c : Rχ => c.val w) he)
  let w := unitaryParameter χ z
  refine (leviInduction_isIrreducible_iff_of_pointImage d.p d.l d.n hp d.radical hl hmul d₀ U₀
    (parabolicPoints_eq χ ψ d.realizes) (leviPoints_eq χ ψ d.realizes)
    (radicalPoints_eq χ ψ d.realizes)
    (ρ.twist w.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ w))
    (twistObject χ w A) (LinearEquiv.refl ℂ A) (parameterHomeomorph χ) ?_ ?_).mp
    (hirr w ((hmem w).mpr hz) z.property.2)
  · intro m
    rw [d.levi_comp]
    rfl
  · intro m x
    change (w.val m : ℂ) • A.representation (parameterHomeomorph χ m) x =
      (w.val ((parameterHomeomorph χ).symm (parameterHomeomorph χ m)) : ℂ) •
        A.representation (parameterHomeomorph χ m) x
    rw [ContinuousMulEquiv.symm_apply_apply]

/-- One nonzero regular factor suffices for the inverse estimate on the
unitary torus, even for inducing data that are only unitarizable. -/
theorem irreducible_bound (hi : A.IsIrreducible) (ha : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) :
    ∃ (a : Rχ) (C : ℝ), a ≠ 0 ∧ ∀ z : Xu, a.val (unitaryParameter χ z) ≠ 0 →
      ∃ hz : unitaryParameter χ z ∈ p.regularRegion, ∀ f : CompactInductionPicture d₀ K A,
        ‖compactNormModel χ hG A K hK ψ hψ hψK b f‖ ≤ C *
          ‖compactNormModel χ hG A K hK ψ' hψ' hψ'K b
            (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩ f)‖ := by
  let co := compactOpenCofinal_of_nonarchimedean (levi χ)
  let : A.representation.IsIrreducible := hi
  let : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) A.representation.asModule
  let : A.contragredient.representation.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff co A ha).mpr hi
  let : Nontrivial A.contragredient :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) A.contragredient.representation.asModule
  have hd := (SmoothRep.isAdmissible_contragredient_iff co A).mpr ha
  have hf := SmoothRep.contragredient_hasFiniteLength co A ha (SmoothRep.hasFiniteLength_of_isIrreducible hi)
  have hu : IsUnitarizable A.contragredient.representation := (isUnitarizable_iff_of_conjugateEquiv
    (ρ := A.representation) (σ := A.contragredient.representation) (b.smoothDualEquiv co ha)
    (b.toSmoothDual_apply_action ha.1)).mp ⟨b⟩
  let q := continuedPairOfUnitarizable χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A.contragredient hd hf hu
  obtain ⟨C,_,hC⟩ := exists_uniform_compactForward_inverse_bound χ hG A K hK ψ hψ hψK b
    ψ' hψ' hψ'K p q ha
  obtain ⟨a,ha',hirr⟩ := irreducibility_factor χ hG A ψ hψ hi ha ⟨b⟩
  obtain ⟨a',ha'',hirr'⟩ := irreducibility_factor χ hG A ψ' hψ' hi ha ⟨b⟩
  let c := unramifiedRegularInversion (normCharacters χ) q.presentation.denominator
  have hc : c ≠ 0 := fun h => (q.presentation.denominator_ne_zero q.nonempty_region)
    ((unramifiedRegularInversion (normCharacters χ)).injective
      (h.trans (map_zero (unramifiedRegularInversion (normCharacters χ))).symm))
  let := rationalUnramifiedRegularFunctions_isDomain (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
  refine ⟨a * a' * (p.presentation.denominator * c),C,
    mul_ne_zero (mul_ne_zero ha' ha'') (mul_ne_zero (p.presentation.denominator_ne_zero p.nonempty_region) hc),?_⟩
  intro z hz
  let w := unitaryParameter χ z
  change (a.val w * a'.val w) * (p.presentation.denominator.val w * q.presentation.denominator.val w⁻¹) ≠ 0 at hz
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hz
  have hi₀ := hirr z (mul_ne_zero_iff.mp hl).1
  have hi₁ := hirr' z (mul_ne_zero_iff.mp hl).2
  have hw : w ∈ regularLocus χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q := mul_ne_zero_iff.mp hr
  refine ⟨hw.1,hC z ⟨hw,?_,?_⟩ hi₀⟩
  · exact continuedPair_operator_bijective_of_irreducible χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p
      ⟨w,hw.1⟩ ((Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv d₀ U₀
        (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) (twistObject χ w A))).mp hi₀)
      ((Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv d₁ U₁
        (DynamicOppositeCanonicalScalar.radical_unimodular ψ' hG) (twistObject χ w A))).mp hi₁)
  · have hAw : (twistObject χ w A).IsAdmissible :=
      (SmoothRep.isAdmissible_twist_iff (parameterTransport χ w).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ w)) A).mpr ha
    apply (reverseDual_bijective_iff_compact χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q ⟨w,hw⟩).mpr
    apply (forward_bijective_iff_compact χ hG A.contragredient K hK ψ' hψ' hψ'K ψ hψ hψK q ⟨w⁻¹,hw.2⟩).mp
    exact continuedPair_operator_bijective_of_irreducible χ hG K hK ψ' hψ' hψ'K ψ hψ hψK
      A.contragredient q ⟨w⁻¹,hw.2⟩
      (actualDualInduction_isIrreducible χ A hG ψ' hψ' K hK hψ'K w hAw hi₁)
      (actualDualInduction_isIrreducible χ A hG ψ hψ K hK hψK w hAw hi₀)

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
