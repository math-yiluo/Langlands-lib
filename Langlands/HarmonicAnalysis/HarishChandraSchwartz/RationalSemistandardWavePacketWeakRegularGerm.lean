import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularOperator
import Langlands.Representation.Plancherel.ContinuedIntertwiningScalar

/-! # Evaluation using the regular germ of a normalized comparison -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters radical_isClosed)
open DynamicOppositeCanonicalScalar (parameterProjection_continuous)
open ActualCommonLeviCoherence (ParabolicPresentation fiber)
open ActualCommonLeviTensor (ContinuedPair genericLocus coefficientFiber)
open ActualCommonLeviCompactTensor (compactFiber compactTensorEquiv compactComparison)
open ActualCommonLeviRationalTensor (ScalarInverseData compactReverseInverse_scalar)
open ActualCommonLeviV3
  (UnitaryComparisonFamily unitaryParameter HasDenseGenericLocus IsRegularUnitaryExtension compactValue)
open UnramifiedOperatorFamily

open private modulusParameter oppositeCoefficient compactOperatorAt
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

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P Q : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter)
    (commonDecomposition χ Q.cocharacter Q.centralizer_eq) (radical_isClosed Q.cocharacter))
  (hδ' : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ Q.cocharacter Q.centralizer_eq) (radical_isClosed Q.cocharacter)
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))

set_option hygiene false in
local notation "X" => unramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "H" => DynamicOppositeStandardIntertwining.parameterScheme χ
set_option hygiene false in
local notation "hH" => DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χ hG
set_option hygiene false in
local notation "V₀" => compactFiber χ K P.cocharacter P.centralizer_eq A
set_option hygiene false in
local notation "V₁" => compactFiber χ K Q.cocharacter Q.centralizer_eq A
set_option hygiene false in
local notation "D₁" => CompactInductionPicture (commonDecomposition χ Q.cocharacter Q.centralizer_eq)
  K A.contragredient
set_option hygiene false in
local notation "Ω" => pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq Q.cocharacter
set_option hygiene false in
local notation "Ω'" => pairFullDomainRegion χ K hK Q.cocharacter Q.centralizer_eq P.cocharacter
set_option hygiene false in
local notation "J" => DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter
  P.centralizer_eq P.iwasawa Q.cocharacter Q.centralizer_eq Q.iwasawa hδ
set_option hygiene false in
local notation "J'" => DynamicCommonLeviCompact.compactFamily χ hG K hK Q.cocharacter
  Q.centralizer_eq Q.iwasawa P.cocharacter P.centralizer_eq P.iwasawa hδ'
set_option hygiene false in
local notation "JAt" => compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
  Q.cocharacter Q.centralizer_eq Q.iwasawa hδ

variable
  (p : ContinuedPair χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa A)
  (q : ContinuedPair χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa
    P.cocharacter P.centralizer_eq P.iwasawa A.contragredient)
  (d : ScalarInverseData χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa A p q)
  (U : UnitaryComparisonFamily χ A P.cocharacter P.centralizer_eq Q.cocharacter Q.centralizer_eq)
  (hD : HasDenseGenericLocus χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa p q)
  (hU : IsRegularUnitaryExtension χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa
    Q.cocharacter Q.centralizer_eq Q.iwasawa p q U)
  (p₀ : RationalOperatorContinuationData (Ω A) (J A))
  (p₁ : RationalOperatorContinuationData (Ω A.contragredient) (J A.contragredient))
  (p₂ : RationalOperatorContinuationData (Ω' A.contragredient) (J' A.contragredient))

set_option hygiene false in
local notation "D" => genericLocus χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
  Q.cocharacter Q.centralizer_eq Q.iwasawa A p q
set_option hygiene false in
local notation "Jc" => compactComparison χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
  Q.cocharacter Q.centralizer_eq Q.iwasawa A p q
set_option hygiene false in
local notation "Uc" => compactValue χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa
  Q.cocharacter Q.centralizer_eq Q.iwasawa U

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6400000 in
include p q d hD hU in
/-- The two continued forward operators give the normalized compact value
times the actual dual scalar on their common regular unitary region. The
particular continued presentations used to certify the normalized comparison
need not be regular there. -/
theorem compactOperators_eq_scalar_mul_regularGerm (v : D₁) (ℓ : D₁ →ₗ[ℂ] ℂ)
    (hℓ : ℓ v = 1) (z : Xu)
    (hz₀ : unitaryParameter χ z ∈ p₀.regularRegion)
    (hz₁ : (unitaryParameter χ z)⁻¹ ∈ p₁.regularRegion)
    (hz₂ : (unitaryParameter χ z)⁻¹ ∈ p₂.regularRegion) :
    TensorProduct.map (JAt A (unitaryParameter χ z)) (JAt A.contragredient (unitaryParameter χ z)⁻¹) =
      p₂.continuedCompositeScalar p₁ v ℓ ⟨(unitaryParameter χ z)⁻¹, hz₂, hz₁⟩ • Uc z := by
  obtain ⟨O, num, den, hzO, ⟨hO, hpoly, hden, hnum⟩, hUc⟩ := hU z
  obtain ⟨G₀, hG₀, _, hsubG, hdense, _⟩ := hD.2.2.2
  let R := (p₀.regularRegion ∩ (fun x : X => x⁻¹) ⁻¹'
    (p₂.regularRegion ∩ p₁.regularRegion)) ∩ O
  let left (x : R) : V₀ →ₗ[ℂ] V₁ :=
    TensorProduct.map (p₀.continuedOperator ⟨x.val, x.property.1.1⟩)
      (p₁.continuedOperator ⟨x.val⁻¹, x.property.1.2.2⟩)
  let normalized (x : R) : V₀ →ₗ[ℂ] V₁ := (den.val x.val)⁻¹ • num x.val
  let scalar (x : R) :=
    p₂.continuedCompositeScalar p₁ v ℓ ⟨x.val⁻¹, x.property.1.2⟩
  let right (x : R) : V₀ →ₗ[ℂ] V₁ := scalar x • normalized x
  let xz : R := ⟨unitaryParameter χ z, ⟨hz₀, hz₂, hz₁⟩, hzO⟩
  have hrOpen : IsOpen R :=
    (p₀.regularRegion_isOpen.inter
      ((p₂.regularRegion_isOpen.inter p₁.regularRegion_isOpen).preimage continuous_inv)).inter hO
  have hleft : IsRationalOperatorOn R left :=
    (p₀.continuedOperator_rational.restrict (fun _ hx => hx.1.1)).tensor
      (p₁.continuedOperator_rational.inversion.restrict (fun _ hx => hx.1.2.2))
  have hnorm : IsRationalOperatorOn R normalized := by
    refine ⟨den, fun x => hden x.val x.property.2, fun w => ?_⟩
    convert (hpoly w).restrict (Set.subset_univ R) using 1
    funext x
    change den.val x.val • ((den.val x.val)⁻¹ • num x.val w) = num x.val w
    rw [smul_smul, mul_inv_cancel₀ (hden x.val x.property.2), one_smul]
  obtain ⟨a, b, _, hb, _, hval⟩ := continuedCompositeRationalScalar_spec
    H (parameterProjection_continuous χ) hH p₂ p₁
    (q.nonempty_region.mono q.converges) (d.forwardDual.nonempty_region.mono d.forwardDual.converges) v ℓ
  let a' := unramifiedRegularInversion (normCharacters χ) a
  let b' := unramifiedRegularInversion (normCharacters χ) b
  have hright : IsRationalOperatorOn R right := by
    have hr := hnorm.regularRatioSmul a' b' (fun x => hb ⟨x.val⁻¹, x.property.1.2⟩)
    have he : right = fun x : R => (a'.val x.val / b'.val x.val) • normalized x := by
      funext x
      exact congrArg (· • normalized x) (hval ⟨x.val⁻¹, x.property.1.2⟩)
    exact he.symm ▸ hr
  have hF (x : R) := compactOperatorAt_eq_continuedOperator χ P.cocharacter P.centralizer_eq
    hG K hK P.iwasawa Q.cocharacter Q.centralizer_eq Q.iwasawa hδ A
    p₀ p.isOpen_region p.nonempty_region p.converges ⟨x.val, x.property.1.1⟩
  have hFdual (x : R) := compactOperatorAt_eq_continuedOperator χ P.cocharacter P.centralizer_eq
    hG K hK P.iwasawa Q.cocharacter Q.centralizer_eq Q.iwasawa hδ A.contragredient
    p₁ d.forwardDual.isOpen_region d.forwardDual.nonempty_region d.forwardDual.converges
    ⟨x.val⁻¹, x.property.1.2.2⟩
  have heq := rationalUnramifiedOperator_eq_of_eqOn_isOpen H (parameterProjection_continuous χ) hH
    (hrOpen.inter hG₀) (hdense.inter_open_nonempty R hrOpen ⟨xz.val, xz.property⟩)
    (show R ∩ G₀ ⊆ R from Set.inter_subset_left) left right hleft hright (by
      intro x hx
      let y : R := ⟨x, hx.1⟩
      let g : D := ⟨x, hsubG hx.2⟩
      let j : ℂ := d.scalarNumerator.val x / d.scalarDenominator.val x
      have hj : j ≠ 0 := div_ne_zero (d.numerator_nonzero g) (d.denominator_nonzero g)
      have hFirst := (hF y).symm.trans (compactOperatorAt_eq_pair
        χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa Q.cocharacter Q.centralizer_eq
        Q.iwasawa hδ A p₀ p y.property.1.1 g.property.choose.1)
      have hDual := (hFdual y).symm.trans (compactOperatorAt_eq_pair
        χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa Q.cocharacter Q.centralizer_eq
        Q.iwasawa hδ A.contragredient p₁ d.forwardDual y.property.1.2.2 (d.forward_regular g))
      have hRdual := compactOperatorAt_eq_continuedOperator
        χ Q.cocharacter Q.centralizer_eq hG K hK Q.iwasawa P.cocharacter P.centralizer_eq
        P.iwasawa hδ' A.contragredient p₂ q.isOpen_region q.nonempty_region q.converges
        ⟨x⁻¹, y.property.1.2.1⟩
      have hRev := hRdual.symm.trans (compactOperatorAt_eq_pair
        χ Q.cocharacter Q.centralizer_eq hG K hK Q.iwasawa P.cocharacter P.centralizer_eq
        P.iwasawa hδ' A.contragredient p₂ q y.property.1.2.1 g.property.choose.2)
      have hs : scalar y = j := by
        change endomorphismScalarCoefficient v ℓ
          ((p₁.continuedOperator ⟨x⁻¹, y.property.1.2.2⟩).comp
            (p₂.continuedOperator ⟨x⁻¹, y.property.1.2.1⟩)) = j
        exact (congrArg (endomorphismScalarCoefficient v ℓ)
          ((congrArg₂ LinearMap.comp hDual hRev).trans (d.forward_reverse g))).trans
          (endomorphismScalarCoefficient_smul_id v ℓ hℓ j)
      have hComp₀ : Jc g = j⁻¹ • TensorProduct.map
          (p.presentation.continuedOperator ⟨x, g.property.choose.1⟩)
          (d.forwardDual.presentation.continuedOperator ⟨x⁻¹, d.forward_regular g⟩) :=
        (congrArg (TensorProduct.map
          (p.presentation.continuedOperator ⟨x, g.property.choose.1⟩))
          (compactReverseInverse_scalar χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
            Q.cocharacter Q.centralizer_eq Q.iwasawa A p q d g)).trans
          (by rw [inv_div, TensorProduct.map_smul_right])
      have hComp : Jc g = j⁻¹ • left y :=
        hComp₀.trans (congrArg (j⁻¹ • ·) (congrArg₂ TensorProduct.map hFirst.symm hDual.symm))
      have hNorm : normalized y = Jc g := by
        change (den.val x)⁻¹ • num x = Jc g
        rw [hnum g y.property.2, smul_smul, inv_mul_cancel₀ (hden x y.property.2), one_smul]
      have hcancel : j • j⁻¹ • left y = left y :=
        (smul_smul j j⁻¹ (left y)).trans
          ((congrArg (· • left y) (mul_inv_cancel₀ hj)).trans (one_smul ℂ (left y)))
      change left y = scalar y • normalized y
      exact ((congrArg₂ (fun (c : ℂ) (L : V₀ →ₗ[ℂ] V₁) => c • L) hs
        (hNorm.trans hComp)).trans hcancel).symm) xz
  exact (congrArg₂ TensorProduct.map (hF xz) (hFdual xz)).trans
    (heq.trans (congrArg (scalar xz • ·) (hUc z hzO).symm))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
include p q d hD hU in
/-- The modulus-shifted coefficient has the normalized comparison limit
at a unitary point where the three full-domain presentations are regular. -/
theorem tendsto_oppositeCoefficient_of_regularGerm (v : D₁) (ℓ : D₁ →ₗ[ℂ] ℂ)
    (hℓ : ℓ v = 1) (z : Xu)
    (hz₀ : unitaryParameter χ z ∈ p₀.regularRegion)
    (hz₁ : (unitaryParameter χ z)⁻¹ ∈ p₁.regularRegion)
    (hz₂ : (unitaryParameter χ z)⁻¹ ∈ p₂.regularRegion)
    (w : fiber χ A K P z) (m : DynamicOppositeStandardIntertwining.levi χ) :
    Tendsto (fun ε : ℝ => oppositeCoefficient χ hG K hK P Q hδ A
      (unitaryParameter χ z)
      (unitaryParameter χ z * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) w m)
      (𝓝[>] 0) (𝓝 (p₂.continuedCompositeScalar p₁ v ℓ
        ⟨(unitaryParameter χ z)⁻¹, hz₂, hz₁⟩ *
        compactOppositeCoefficientAt χ K Q A m
          (compactTensorEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa
            A (unitaryParameter χ z) (U z w)))) := by
  let x := unitaryParameter χ z
  let c := p₂.continuedCompositeScalar p₁ v ℓ ⟨x⁻¹, hz₂, hz₁⟩
  let E₀ := compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A x
  let E₁ := compactTensorEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa A x
  let evaluate := compactOppositeCoefficientAt χ K Q A m
  have h := compactOperators_eq_scalar_mul_regularGerm χ hG K hK P Q hδ hδ' A
    p q d U hD hU p₀ p₁ p₂ v ℓ hℓ z hz₀ hz₁ hz₂
  have he : Uc z (E₀ w) = E₁ (U z w) := by
    change E₁ (U z (E₀.symm (E₀ w))) = E₁ (U z w)
    rw [E₀.symm_apply_apply]
  have hvalue : oppositeCoefficient χ hG K hK P Q hδ A x x w m = c * evaluate (E₁ (U z w)) :=
    (oppositeCoefficient_eq_compactValue χ hG K hK P Q hδ A x x w m).trans
      ((congrArg (fun L : V₀ →ₗ[ℂ] V₁ => evaluate (L (E₀ w))) h).trans
        ((evaluate.map_smul c (Uc z (E₀ w))).trans (congrArg (c * evaluate ·) he)))
  have hlim := tendsto_oppositeCoefficient_modulus χ hG K hK P Q hδ A
    p₀ p.isOpen_region p.nonempty_region p.converges hz₀ w m
  exact Eq.mp (congrArg (fun r : ℂ =>
    Tendsto (fun ε : ℝ => oppositeCoefficient χ hG K hK P Q hδ A x
      (x * modulusParameter χ P.cocharacter P.centralizer_eq hG ε) w m) (𝓝[>] 0) (𝓝 r)) hvalue) hlim

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
