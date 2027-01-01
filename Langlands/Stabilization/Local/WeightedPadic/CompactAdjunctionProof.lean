import Langlands.Stabilization.Local.WeightedPadic.CompactAdjunction
import Langlands.Stabilization.Local.WeightedPadic.HermitianTestsProof
import Langlands.Stabilization.Local.WeightedPadic.ReturnScalar

/-! # A constant adjunction factor from two fixed coefficients -/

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
open scoped ComplexConjugate
open private irreducibility_factor from Langlands.Stabilization.Local.WeightedPadic.IntertwiningBound
open private Return.composite_scalar from Langlands.Stabilization.Local.WeightedPadic.ReturnScalar

private theorem adjunction_of_tests
    {V W E H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : V ≃ₗ[ℂ] E) (N : W ≃ₗ[ℂ] H) (J : V →ₗ[ℂ] W) (O : W →ₗ[ℂ] V)
    (hj : Function.Surjective J) (r : ℝ) (hr : 0 < r) (hn : ∀ x, ‖N (J x)‖ = r * ‖M x‖)
    (c : ℂ) (hc : ∀ x, O (J x) = c • x) (f : V) (g : W) (a d : ℂ) (ha : a ≠ 0)
    (h₁ : inner ℂ (N g) (N (J f)) = a) (h₂ : inner ℂ (M f) (M (O g)) = d)
    (x : V) (y : W) : inner ℂ (M (O y)) (M x) = conj d / a * inner ℂ (N y) (N (J x)) := by
  have hsim (u v : V) : inner ℂ (N (J u)) (N (J v)) = (r : ℂ)^2 * inner ℂ (M u) (M v) := by
    rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four (M u)]
    simp only [← map_smul,← map_add,← map_sub,hn,RCLike.ofReal_mul]
    ring!
  have hadj (u : V) (v : W) :
      inner ℂ (M (O v)) (M u) = conj c / (r : ℂ)^2 * inner ℂ (N v) (N (J u)) := by
    obtain ⟨w,rfl⟩ := hj v
    rw [hc,map_smul,inner_smul_left,hsim,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))]
  have hk : conj d / a = conj c / (r : ℂ)^2 := by
    rw [div_eq_iff ha,← h₂,inner_conj_symm,← h₁,hadj]
  rw [hk,hadj]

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

private theorem generic_similarity (hi : A.IsIrreducible) (ha : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) :
    ∃ a : Rχ, a ≠ 0 ∧ ∀ z : Xu, a.val (unitaryParameter χ z) ≠ 0 →
    ∃ hz : unitaryParameter χ z ∈ p.regularRegion,
      (UnramifiedLeviInduction d₀ U₀ (leviNormCharacters χ)
        (parameterTransport χ (unitaryParameter χ z)) A).IsIrreducible ∧
      Function.Surjective (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ f : CompactInductionPicture d₀ K A,
        ‖compactNormModel χ hG A K hK ψ' hψ' hψ'K b
          (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩ f)‖ =
        r * ‖compactNormModel χ hG A K hK ψ hψ hψK b f‖ := by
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
  obtain ⟨a,ha',hirr⟩ := irreducibility_factor χ hG A ψ hψ hi ha ⟨b⟩
  obtain ⟨a',ha'',hirr'⟩ := irreducibility_factor χ hG A ψ' hψ' hi ha ⟨b⟩
  let c := unramifiedRegularInversion (normCharacters χ) q.presentation.denominator
  have hc : c ≠ 0 := fun h => (q.presentation.denominator_ne_zero q.nonempty_region)
    ((unramifiedRegularInversion (normCharacters χ)).injective
      (h.trans (map_zero (unramifiedRegularInversion (normCharacters χ))).symm))
  let := rationalUnramifiedRegularFunctions_isDomain (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
  refine ⟨a * a' * (p.presentation.denominator * c),
    mul_ne_zero (mul_ne_zero ha' ha'') (mul_ne_zero (p.presentation.denominator_ne_zero p.nonempty_region) hc),?_⟩
  intro z hz
  let w := unitaryParameter χ z
  change (a.val w * a'.val w) * (p.presentation.denominator.val w * q.presentation.denominator.val w⁻¹) ≠ 0 at hz
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hz
  have hi₀ := hirr z (mul_ne_zero_iff.mp hl).1
  have hi₁ := hirr' z (mul_ne_zero_iff.mp hl).2
  have hw : w ∈ regularLocus χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q := mul_ne_zero_iff.mp hr
  have hiw := (Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv d₀ U₀
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) (twistObject χ w A))).mp hi₀
  have hbij := continuedPair_operator_bijective_of_irreducible χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p
    ⟨w,hw.1⟩ hiw ((Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv d₁ U₁
      (DynamicOppositeCanonicalScalar.radical_unimodular ψ' hG) (twistObject χ w A))).mp hi₁)
  refine ⟨hw.1,hiw,((forward_bijective_iff_compact χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p
    ⟨w,hw.1⟩).mp hbij).2,?_⟩
  refine exists_compactForward_similitude χ hG A K hK ψ hψ hψK b ψ' hψ' hψ'K p q ha z
    ⟨hw,hbij,?_⟩ hi₀
  have hAw : (twistObject χ w A).IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff (parameterTransport χ w).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ w)) A).mpr ha
  apply (reverseDual_bijective_iff_compact χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q ⟨w,hw⟩).mpr
  apply (forward_bijective_iff_compact χ hG A.contragredient K hK ψ' hψ' hψ'K ψ hψ hψK q ⟨w⁻¹,hw.2⟩).mp
  exact continuedPair_operator_bijective_of_irreducible χ hG K hK ψ' hψ' hψ'K ψ hψ hψK
    A.contragredient q ⟨w⁻¹,hw.2⟩
    (actualDualInduction_isIrreducible χ A hG ψ' hψ' K hK hψ'K w hAw hi₁)
    (actualDualInduction_isIrreducible χ A hG ψ hψ K hK hψK w hAw hi₀)

/-- On a common principal open, polarization and the two tests determine a
single adjunction factor for the two compact pictures. -/
theorem compactAdjunction : CompactAdjunctionStatement.{u,v} := by
  intro F _ _ _ _ G _ _ χ hG A hi ha K hK ψ hψ hψK ψ' hψ' hψ'K p q b
  let : A.representation.IsIrreducible := hi
  let : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) A.representation.asModule
  obtain ⟨f,g,c,d,hc,hd,hf,hg⟩ := hermitianTests χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q b
  obtain ⟨a,ha',he⟩ := generic_similarity χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p hi ha b
  let := rationalUnramifiedRegularFunctions_isDomain (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
  refine ⟨conj d / c,div_ne_zero ((map_ne_zero _).mpr hd) hc,
    a * q.presentation.denominator,mul_ne_zero ha' (q.presentation.denominator_ne_zero q.nonempty_region),?_⟩
  intro z hz
  let w := unitaryParameter χ z
  change a.val w * q.presentation.denominator.val w ≠ 0 at hz
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hp,hir,hj,r,hr',hn⟩ := he z hl
  obtain ⟨s,hs⟩ := Return.composite_scalar χ hG K hK ψ hψ hψK ψ' hψ' hψ'K p q ⟨w,hp,hr⟩ hir
  refine ⟨hp,hr,fun x y => ?_⟩
  rw [← compactNormModel_inner χ hG A K hK ψ hψ hψK b,
    ← compactNormModel_inner χ hG A K hK ψ' hψ' hψ'K b]
  refine adjunction_of_tests _ _ (p.presentation.continuedOperator ⟨w,hp⟩)
    (q.presentation.continuedOperator ⟨w,hr⟩) hj r hr' hn s (fun v => LinearMap.congr_fun hs v)
    f g c d hc ?_ ?_ x y
  · rw [compactNormModel_inner,hf]
  · rw [compactNormModel_inner,hg]

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
