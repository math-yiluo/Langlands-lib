import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm
import Langlands.Representation.Plancherel.ActualCommonLeviV3Statement
import Langlands.Representation.Plancherel.RationalUnitaryOperatorCancellation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Group.CompactOpen

/-! # Regular values of the compact operators in the regularized weak coefficient -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicCommonLeviComposition DynamicOppositeStandardIntertwining
open DynamicOppositeCanonicalScalar (parameterProjection_continuous)
open UnramifiedOperatorFamily

open private compactOperatorAt modulusParameter oppositeCoefficient compactOperatorIdentityEval
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

local notation "dynamicLevi" => DynamicOppositeStandardIntertwining.levi
local notation "dynamicRadical" => DynamicOppositeStandardIntertwining.radical
local notation "dynamicParabolic" => DynamicOppositeStandardIntertwining.parabolic

section Operators

variable (χ ψ : Cochar) (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hψK : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (ψ' : Cochar) (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ', ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Ω" => pairFullDomainRegion χ K hK ψ hψ ψ' A
local notation "V₀" => CompactInductionPicture (commonDecomposition χ ψ hψ) K A
local notation "V₁" => CompactInductionPicture (commonDecomposition χ ψ' hψ') K A
local notation "J" => DynamicCommonLeviCompact.compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A
local notation "J₀" => compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A
local notation "Pair" => ActualCommonLeviTensor.ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A

/-- The compact operator agrees with a full-domain rational presentation
at every parameter where that presentation has nonzero denominator. -/
theorem compactOperatorAt_eq_continuedOperator
    (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (z : p.regularRegion) : J₀ z.val = p.continuedOperator z := by
  classical
  by_cases hz : z.val ∈ Ω
  · rw [compactOperatorAt, dite_eq_left hz]
    exact (p.continuedOperator_agrees ⟨z.val, hz⟩).symm
  rw [compactOperatorAt, dite_eq_right hz]
  have hp : ∃ q : Pair, z.val ∈ q.regularRegion := by
    let q : Pair := ⟨hδ, D, hD, hne, hDΩ,
      ⟨p.denominator, fun x => p.denominator_nonzero ⟨x.val, hDΩ x.property⟩,
        p.numerator, p.polynomial, fun x => p.clears ⟨x.val, hDΩ x.property⟩⟩⟩
    exact ⟨q, z.property⟩
  rw [dite_eq_left hp]
  let q := hp.choose
  let R := q.regularRegion ∩ p.regularRegion
  have hsub : q.region ⊆ R := fun x hx =>
    ⟨q.presentation.subset_regularRegion hx, p.subset_regularRegion (q.converges hx)⟩
  let f (x : R) : V₀ →ₗ[ℂ] V₁ :=
    q.presentation.continuedOperator ⟨x.val, x.property.1⟩
  let g (x : R) : V₀ →ₗ[ℂ] V₁ :=
    p.continuedOperator ⟨x.val, x.property.2⟩
  have he := rationalUnramifiedOperator_eq_of_eqOn_isOpen (parameterScheme χ)
    (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
    q.isOpen_region q.nonempty_region hsub f g
    (q.presentation.continuedOperator_rational.restrict Set.inter_subset_left)
    (p.continuedOperator_rational.restrict Set.inter_subset_right) (by
      intro x hx
      exact (q.presentation.continuedOperator_agrees ⟨x, hx⟩).trans
        (p.continuedOperator_agrees ⟨x, q.converges hx⟩).symm)
  exact he ⟨z.val, hp.choose_spec, z.property⟩

/-- On the common regular region, the selector also agrees with a specified
continuation from a nonempty open convergence region. -/
theorem compactOperatorAt_eq_pair
    (p : RationalOperatorContinuationData Ω J) (q : Pair)
    {z : X} (hp : z ∈ p.regularRegion) (hq : z ∈ q.regularRegion) :
    J₀ z = q.presentation.continuedOperator ⟨z, hq⟩ := by
  rw [compactOperatorAt_eq_continuedOperator χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p
    q.isOpen_region q.nonempty_region q.converges ⟨z, hp⟩]
  have he := rationalOperatorContinuationData_natural (parameterScheme χ)
    (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
    q.presentation p LinearMap.id LinearMap.id q.isOpen_region q.nonempty_region
    subset_rfl q.converges (fun _ _ => by rw [LinearMap.comp_id, LinearMap.id_comp]; rfl)
    ⟨z, hq, hp⟩
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using he

/-- On the regular region, any fixed-vector scalar test of the compact operator
is continuous in the full unramified parameter. -/
theorem continuousAt_compactOperatorAt_apply
    (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    {z : X} (hz : z ∈ p.regularRegion) (v : V₀) (ℓ : V₁ →ₗ[ℂ] ℂ) :
    ContinuousAt (fun x => ℓ (J₀ x v)) z := by
  have hb := continuous_unramifiedRegularFunction (normCharacters χ) p.denominator
  have hnum := continuous_of_polynomial_univ (fun x => ℓ (p.numerator x v))
    ((p.polynomial v).linearMap ℓ)
  have hreg : IsOpen p.regularRegion := isOpen_ne_fun hb continuous_const
  apply ((hb.continuousAt.inv₀ hz).smul hnum.continuousAt).congr
  filter_upwards [hreg.mem_nhds hz] with x hx
  rw [compactOperatorAt_eq_continuedOperator χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p
    hD hne hDΩ ⟨x, hx⟩]
  exact (ℓ.map_smul _ _).symm

end Operators

section Modulus

variable (χ ψ : Cochar) (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hG : IsConnectedReductive G)

theorem modulusParameter_zero : modulusParameter χ ψ hψ hG 0 = 1 := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro m
  change realPowerCharacter _ 0 m = 1
  rw [realPowerCharacter_zero]
  rfl

theorem continuous_modulusParameter : Continuous (modulusParameter χ ψ hψ hG) := by
  let M := rationalPoints (parameterScheme χ)
  let δ₀ := HaarModulus.closedRestrictCharacter (dynamicRadical ψ) (radical_isClosed ψ) (dynamicLevi χ)
    (commonDecomposition χ ψ hψ).levi_le_normalizer
  let δ := δ₀.comp (parameterHomeomorph χ).toMulEquiv.toMonoidHom
  have hδ₀ : Continuous δ₀ := Langlands.Weil.continuous_of_open_kernel _
    (HaarModulus.isOpen_ker_closedRestrictCharacter (dynamicRadical ψ) (radical_isClosed ψ)
      (dynamicLevi χ) (commonDecomposition χ ψ hψ).levi_le_normalizer)
  have hδ : Continuous δ := hδ₀.comp (parameterHomeomorph χ).continuous
  have hreal : Continuous (fun w : ℝ × M => (((δ w.2 : ℝ≥0ˣ) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (hδ.comp continuous_snd))
  have hval : Continuous (fun w : ℝ × M => (realPowerCharacter δ w.1 w.2 : ℂ)) := by
    simp only [coe_realPowerCharacter]
    exact Complex.continuous_ofReal.comp (hreal.rpow continuous_fst (fun w => Or.inl (by
      exact_mod_cast (δ w.2).ne_zero)))
  let θ (ε : ℝ) := (modulusParameter χ ψ hψ hG ε).val
  have hθ : Continuous θ := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun w : ℝ × M => realPowerCharacter δ w.1 w.2)
    apply Units.continuous_iff.mpr
    refine ⟨hval, ?_⟩
    have hneg : Continuous (fun w : ℝ × M => (-w.1, w.2)) :=
      continuous_fst.neg.prodMk continuous_snd
    simpa only [realPowerCharacter_neg, MonoidHom.inv_apply] using hval.comp' hneg
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr hθ

end Modulus

section Coefficient

open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv)
open ActualCommonLeviCompactTensor (compactFiber compactTensorEquiv dualCompactEquiv)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq) (radical_isClosed P'.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Ω" => pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A
local notation "J" => DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter
  P.centralizer_eq P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A

/-- Continuity of the opposite-pair coefficient in the parameter of its first operator,
with the inducing fiber and the inverse-parameter dual operator fixed. -/
theorem continuousAt_oppositeCoefficient
    (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (z : X) {z' : X} (hz' : z' ∈ p.regularRegion)
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : dynamicLevi χ) :
    ContinuousAt (fun x => oppositeCoefficient χ hG K hK P P' hδ A z x w m) z' := by
  let first (x : X) := compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK
    P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A z x
  let second : _ →ₗ[ℂ] SmoothDual A.representation :=
    (compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK
    P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹ z⁻¹).comp
      (dualInductionEquiv χ hG P.cocharacter P.centralizer_eq A z).toLinearEquiv.toLinearMap
  change ContinuousAt (fun x => coefficientTensorMap A
    (TensorProduct.map (first x) second
      ((tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).symm w)) m) z'
  generalize (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).symm w = t
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul]
    let ℓ := (second w).val.comp ((A.representation m).comp
      (compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A 1))
    exact continuousAt_compactOperatorAt_apply χ P.cocharacter P.centralizer_eq hG K hK
      P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A p hD hne hDΩ hz'
      (DynamicCommonLeviCompact.compactEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa z A v) ℓ
  | add v w hv hw =>
    convert hv.add hw using 1
    funext x
    simp only [Pi.add_apply, map_add, LocallyConstant.add_apply]

/-- At a regular parameter the positively twisted coefficient has right limit
equal to the untwisted value of the two opposite operators. -/
theorem tendsto_oppositeCoefficient_modulus
    (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    {z : X} (hz : z ∈ p.regularRegion)
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : dynamicLevi χ) :
    Tendsto (fun ε : ℝ => oppositeCoefficient χ hG K hK P P' hδ A z
      (z * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) w m)
      (𝓝[>] 0) (𝓝 (oppositeCoefficient χ hG K hK P P' hδ A z z w m)) := by
  have h := continuousAt_oppositeCoefficient χ hG K hK P P' hδ A p hD hne hDΩ z hz w m
  have hpath : Continuous (fun ε : ℝ => z * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) :=
    continuous_const.mul (continuous_modulusParameter χ P.cocharacter P.centralizer_eq hG)
  have hzero : z * modulusParameter χ P.cocharacter P.centralizer_eq hG 0 = z := by
    rw [modulusParameter_zero, mul_one]
  exact h.tendsto.comp ((hpath.tendsto' 0 z hzero).mono_left nhdsWithin_le_nhds)

/-- Evaluate both factors of a compact tensor at the identity and take the
resulting coefficient at the Levi element. -/
def compactOppositeCoefficientAt (m : dynamicLevi χ) :
    compactFiber χ K P'.cocharacter P'.centralizer_eq A →ₗ[ℂ] ℂ :=
  let evalDual : _ →ₗ[ℂ] SmoothDual A.representation :=
    compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A.contragredient 1
  (LocallyConstant.evalₗ ℂ m).comp ((coefficientTensorMap A).comp
    (TensorProduct.map
      (compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A 1) evalDual))

/-- In the fixed compact tensor, the two selected operators act before
evaluation, with the original input parameter used for both restrictions. -/
theorem oppositeCoefficient_eq_compactValue (z z' : X)
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z) (m : dynamicLevi χ) :
    oppositeCoefficient χ hG K hK P P' hδ A z z' w m =
      compactOppositeCoefficientAt χ K P' A m
        (TensorProduct.map
          (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
            P'.centralizer_eq P'.iwasawa hδ A z')
          (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
            P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹)
          (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z w)) := by
  let e := compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A 1
  let eDual : _ →ₗ[ℂ] SmoothDual A.representation :=
    compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A.contragredient 1
  let J₁ := compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
    P'.centralizer_eq P'.iwasawa hδ A z'
  let J₂ := compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
    P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹
  let S := (DynamicCommonLeviCompact.compactEquiv χ hG K hK P.cocharacter
    P.centralizer_eq P.iwasawa z A).toLinearMap
  let R := (dualCompactEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).toLinearMap
  let t := (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).symm w
  change coefficientTensorMap A (TensorProduct.map (e.comp (J₁.comp S)) (eDual.comp (J₂.comp R)) t) m =
    coefficientTensorMap A (TensorProduct.map e eDual (TensorProduct.map J₁ J₂ (TensorProduct.map S R t))) m
  have h :=
    (congrArg (TensorProduct.map e eDual) (TensorProduct.map_map J₁ J₂ S R t)).trans
      (TensorProduct.map_map e eDual (J₁.comp S) (J₂.comp R) t)
  exact congrArg (fun x : CoefficientTensor A => coefficientTensorMap A x m) h.symm

open ActualCommonLeviTensor (ContinuedPair genericLocus genericComparison)
open ActualCommonLeviCompactTensor (compactComparison compactReverseInverse compactComparison_square)
open ActualCommonLeviRationalTensor (ScalarInverseData compactReverseInverse_scalar)

variable
  (p : ContinuedPair χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa P'.cocharacter
    P'.centralizer_eq P'.iwasawa A)
  (q : ContinuedPair χ hG K hK P'.cocharacter P'.centralizer_eq P'.iwasawa P.cocharacter
    P.centralizer_eq P.iwasawa A.contragredient)
  (d : ScalarInverseData χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa P'.cocharacter
    P'.centralizer_eq P'.iwasawa A p q)

local notation "D" => genericLocus χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
  P'.cocharacter P'.centralizer_eq P'.iwasawa A p q
local notation "V₀" => compactFiber χ K P.cocharacter P.centralizer_eq A
local notation "V₁" => compactFiber χ K P'.cocharacter P'.centralizer_eq A
local notation "Jc" => compactComparison χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
  P'.cocharacter P'.centralizer_eq P'.iwasawa A p q

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
/-- At a generic parameter the untwisted tensor of the two opposite
operators has the same coefficient as the normalized comparison multiplied
by the round-trip scalar of the dual pair. -/
theorem oppositeCoefficient_eq_scalar_mul_generic (z : D)
    (hp : compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
      P'.centralizer_eq P'.iwasawa hδ A z.val =
        p.presentation.continuedOperator ⟨z.val, z.property.choose.1⟩)
    (hd : compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
      P'.centralizer_eq P'.iwasawa hδ A.contragredient z.val⁻¹ =
        d.forwardDual.presentation.continuedOperator ⟨z.val⁻¹, d.forward_regular z⟩)
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z.val) (m : dynamicLevi χ) :
    oppositeCoefficient χ hG K hK P P' hδ A z.val z.val w m =
      (d.scalarNumerator.val z.val / d.scalarDenominator.val z.val) *
        compactOppositeCoefficientAt χ K P' A m
          (compactTensorEquiv χ hG K hK P'.cocharacter P'.centralizer_eq P'.iwasawa A z.val
            (genericComparison χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa P'.cocharacter
              P'.centralizer_eq P'.iwasawa A p q z w)) := by
  let c : ℂ := d.scalarNumerator.val z.val / d.scalarDenominator.val z.val
  have hc : c ≠ 0 := div_ne_zero (d.numerator_nonzero z) (d.denominator_nonzero z)
  let S := p.presentation.continuedOperator ⟨z.val, z.property.choose.1⟩
  let R := d.forwardDual.presentation.continuedOperator ⟨z.val⁻¹, d.forward_regular z⟩
  let M : V₀ →ₗ[ℂ] V₁ := TensorProduct.map S R
  let v₀ : V₀ := compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z.val w
  let evaluate := compactOppositeCoefficientAt χ K P' A m
  have hR := compactReverseInverse_scalar χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa A p q d z
  have hJ : Jc z = c⁻¹ • M :=
    (congrArg (TensorProduct.map S) hR).trans (by rw [inv_div, TensorProduct.map_smul_right])
  have hvalue : oppositeCoefficient χ hG K hK P P' hδ A z.val z.val w m = evaluate (M v₀) :=
    (oppositeCoefficient_eq_compactValue χ hG K hK P P' hδ A z.val z.val w m).trans
      (congrArg (fun T : V₀ →ₗ[ℂ] V₁ => evaluate (T v₀))
        (congrArg₂ TensorProduct.map hp hd))
  have hcomp := compactComparison_square χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa A p q z w
  calc
    _ = evaluate (M v₀) := hvalue
    _ = c * evaluate (Jc z v₀) := by
      calc
        evaluate (M v₀) = c * (c⁻¹ * evaluate (M v₀)) := (mul_inv_cancel_left₀ hc _).symm
        _ = c * evaluate ((c⁻¹ • M) v₀) :=
          congrArg (fun s : ℂ => c * s) (evaluate.map_smul c⁻¹ (M v₀)).symm
        _ = _ := congrArg (fun L : V₀ →ₗ[ℂ] V₁ => c * evaluate (L v₀)) hJ.symm
    _ = _ := congrArg (fun x : V₁ => c * evaluate x) hcomp.symm

open ActualCommonLeviV3 (AgreesOnUnitaryGeneric UnitaryComparisonFamily unitaryParameter)

local notation "Ωdual" =>
  pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A.contragredient
local notation "Jdual" => DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter
  P.centralizer_eq P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
/-- On the regular part of the unitary generic locus, the right limit is the
compact evaluation of the normalized comparison times the dual round-trip scalar. -/
theorem tendsto_oppositeCoefficient_of_generic
    (U : UnitaryComparisonFamily χ A P.cocharacter P.centralizer_eq P'.cocharacter
      P'.centralizer_eq)
    (hU : AgreesOnUnitaryGeneric χ hG A K hK P.cocharacter P.centralizer_eq
      P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa p q U)
    (z : unitaryUnramifiedCharacters (normCharacters χ)) (hz : unitaryParameter χ z ∈ D)
    (p₀ : RationalOperatorContinuationData Ω J)
    (p₁ : RationalOperatorContinuationData Ωdual Jdual)
    (hp₀ : unitaryParameter χ z ∈ p₀.regularRegion)
    (hp₁ : (unitaryParameter χ z)⁻¹ ∈ p₁.regularRegion)
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A (unitaryParameter χ z))
    (m : dynamicLevi χ) :
    Tendsto (fun ε : ℝ => oppositeCoefficient χ hG K hK P P' hδ A
      (unitaryParameter χ z)
      (unitaryParameter χ z * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) w m)
      (𝓝[>] 0) (𝓝 ((d.scalarNumerator.val (unitaryParameter χ z) /
        d.scalarDenominator.val (unitaryParameter χ z)) *
        compactOppositeCoefficientAt χ K P' A m
          (compactTensorEquiv χ hG K hK P'.cocharacter P'.centralizer_eq P'.iwasawa
            A (unitaryParameter χ z) (U z w)))) := by
  let x : D := ⟨unitaryParameter χ z, hz⟩
  have hFirst := compactOperatorAt_eq_pair χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A p₀ p hp₀ x.property.choose.1
  have hDual := compactOperatorAt_eq_pair χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient
    p₁ d.forwardDual hp₁ (d.forward_regular x)
  have hScalar := oppositeCoefficient_eq_scalar_mul_generic χ hG K hK P P'
    hδ A p q d x hFirst hDual w m
  let evaluate (v : coefficientFiber χ P'.cocharacter P'.centralizer_eq A (unitaryParameter χ z)) :=
    (d.scalarNumerator.val (unitaryParameter χ z) / d.scalarDenominator.val (unitaryParameter χ z)) *
      compactOppositeCoefficientAt χ K P' A m
        (compactTensorEquiv χ hG K hK P'.cocharacter P'.centralizer_eq P'.iwasawa
          A (unitaryParameter χ z) v)
  have hPoint := DFunLike.congr_fun (hU z hz).symm w
  have hLimit := hScalar.trans (congrArg evaluate hPoint)
  have hTendsto := tendsto_oppositeCoefficient_modulus χ hG K hK P P' hδ A
    p₀ p.isOpen_region p.nonempty_region p.converges hp₀ w m
  have hTarget := congrArg (fun c : ℂ => Tendsto
    (fun ε : ℝ => oppositeCoefficient χ hG K hK P P' hδ A
      (unitaryParameter χ z)
      (unitaryParameter χ z * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) w m)
    (𝓝[>] 0) (𝓝 c)) hLimit
  exact Eq.mp hTarget hTendsto

end Coefficient

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
