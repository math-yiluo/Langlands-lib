import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.Plancherel.RationalUnramifiedScalarCancellation

/-! # Rational presentation with a prescribed compact denominator -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open _root_.AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Aubert.General GroupScheme AlgebraicGeometry.PointTopology
open Plancherel Plancherel.StandardIntertwining Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance prescribedFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance prescribedFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance prescribedFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance prescribedFieldRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance prescribedFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance prescribedGLLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance prescribedGLNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local instance prescribedLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance prescribedLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance prescribedLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance
local instance prescribedLeviTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local notation "A" => embeddedInducing T B π 0
local notation "G" => leviScheme F B
local notation "V" => targetRadical F B σ
local notation "I" => Subgroup.subgroupOf (B.unipotentSubgroup F.Carrier) V
local notation "Q" => QuotientSpace (U := B.unipotentSubgroup F.Carrier) V
local notation "K" => compactOpen F (m + 1)

local instance prescribedTargetMeasurable : MeasurableSpace V := borel _
local instance prescribedTargetBorel : BorelSpace V := ⟨rfl⟩
local instance prescribedIntersectionMeasurable : MeasurableSpace I := borel _
local instance prescribedIntersectionBorel : BorelSpace I := ⟨rfl⟩
local instance prescribedQuotientMeasurable : MeasurableSpace Q := borel _
local instance prescribedQuotientBorel : BorelSpace Q := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : Measure F.Carrier)
  [μF.IsAddHaarMeasure] (μV : Measure (targetRadical F B σ))
  (μI : Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
  [IsHaarMeasure μV] [μV.Regular] [IsMulRightInvariant μV]
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible _ μV μI
    (inversionMeasure F.canonicalTopologicalData B μF σ))

private theorem inv_complex_smul_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {a : ℂ} (ha : a ≠ 0) (v : W) : a⁻¹ • (a • v) = v := by
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2400 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular scalar that clears the compact integral on the decay region and is
nonzero on a sufficiently shifted inversion chamber is the denominator of an
unnormalized rational presentation after pullback to block parameters. -/
theorem exists_unnormalizedPresentation_of_compactNumerator
    (hadm : (A).IsAdmissible) (D : ℕ)
    (hcoeff : ∀ (v : A) (ℓ : SmoothDual (A).representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val ((A).representation x v)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (b : unramifiedRegularFunctions (leviNorms F B))
    (hpoly : IsPolynomialOperatorOn (decayRegion F B σ ((m + 1) * D)) (fun χ =>
      b.val χ.val • unnormalizedCompactOperator F B σ μF μV μI hqν A χ.val
        (domain_twist_eq_top F B σ μF μV μI hqν A hadm D hcoeff χ.2)))
    (hb : ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
        NormalizedIntertwining.regularEval T (parameterRegular F B b) s ≠ 0) :
    ∃ P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation («T» := T) (B := B) μF σ π P ∧
        P.den = parameterRegular F B b := by
  let den := parameterRegular F B b
  let h := schemeCharacterEquiv F B
  let Ωa := decayRegion F B σ ((m + 1) * D) ∩ {χ | b.val χ ≠ 0}
  let Ω := h ⁻¹' Ωa
  let χs := fun s : Fin B.length → ℂ => schemeParameterMap F B (parameterPoint T s)
  obtain ⟨c₀, hc₀⟩ := exists_forall_mem_decayRegion F B σ ((m + 1) * D)
  obtain ⟨c₁, hc₁⟩ := hb
  let c := max c₀ c₁
  have hΩ (s : Fin B.length → ℂ)
      (hs : ∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) :
      χs s ∈ Ω := by
    change h (χs s) ∈ Ωa
    dsimp only [h, χs]
    rw [schemeCharacterEquiv_schemeParameterMap]
    exact ⟨hc₀ s fun ij hij => (le_max_left _ _).trans_lt (hs ij hij),
      hc₁ s fun ij hij => (le_max_right _ _).trans_lt (hs ij hij)⟩
  obtain ⟨s₀, hs₀⟩ := exists_inversionChamber σ c
  have hne : Ω.Nonempty := ⟨χs s₀, hΩ s₀ hs₀⟩
  have hopen : IsOpen Ω := by
    have hnonzero : IsOpen {a : ℂ | a ≠ 0} := isOpen_ne
    exact ((isOpen_decayRegion F B σ _).inter
      (hnonzero.preimage (continuous_unramifiedRegularFunction (leviNorms F B) b))).preimage
      h.continuous
  let J (χ : Ω) := schemeIntertwiner F B σ μF μV μI hqν A hadm D hcoeff ⟨χ.val, χ.2.1⟩
  let Jc (χ : Ω) := (schemeCompactEquiv F B σ A χ.val (J χ)).toLinearMap
  let bs := (unramifiedRegularFunctionsEquiv (leviPointEquiv F B) (schemeNorms F B)).symm b
  have hbs (χ : unramifiedCharacters (schemeNorms F B)) : bs.val χ = b.val (h χ) :=
    unramifiedRegularFunctionsEquiv_symm_apply (leviPointEquiv F B) (schemeNorms F B) b χ
  have hc : IsPolynomialOperatorOn Ω (fun χ => bs.val χ.val • Jc χ) := by
    simp only [hbs]
    exact (isPolynomialOperatorOn_transport_iff (leviPointEquiv F B) (schemeNorms F B) Ωa
      (fun χ => b.val χ.val • unnormalizedCompactOperator F B σ μF μV μI hqν A χ.val
        (domain_twist_eq_top F B σ μF μV μI hqν A hadm D hcoeff χ.2.1))).mpr
      (fun v => (hpoly v).restrict Set.inter_subset_left)
  let g := continuous_leviValuationImageProjection F B
  let hg := leviScheme_isConnectedReductive F B
  let cle (χ : Ω) := bs.val χ.val • Jc χ
  let q : RationalOperatorContinuationData Ω Jc :=
    { denominator := bs
      denominator_nonzero := fun χ => by
        rw [hbs]
        exact χ.2.2
      numerator := polynomialOperatorExtension G g hg hopen hne subset_rfl cle hc
      polynomial := polynomialOperatorExtension_polynomial G g hg hopen hne subset_rfl cle hc
      clears := polynomialOperatorExtension_agrees G g hg hopen hne subset_rfl cle hc }
  let glob (χ : unramifiedCharacters (schemeNorms F B)) :
      (schemeSourceCompactRep F B A χ).IntertwiningMap (schemeTargetCompactRep F B σ A χ) :=
    { toLinearMap := q.numerator χ
      isIntertwining' := fun a =>
        rationalOperatorContinuation_numerator_commutes G g hg hopen hne subset_rfl Jc q
          (fun x => schemeSourceCompactRep F B A x a)
          (fun x => schemeTargetCompactRep F B σ A x a)
          (unramifiedCompactRepresentation_transport_polynomial B.generalSemidirectDecomposition
            (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
            K (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
            (exists_parabolic_mul_compactOpen F B) (leviPointEquiv F B) (schemeNorms F B)
            (continuous_schemeNorms F B) (continuous_sourceProjection F B) A a)
          (unramifiedCompactRepresentation_transport_polynomial (targetDecomposition F B σ)
            (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
            K (isClosed_targetParabolic F B σ) (isCompact_compactOpen F (m + 1))
            (exists_targetParabolic_mul_compactOpen F B σ) (leviPointEquiv F B) (schemeNorms F B)
            (continuous_schemeNorms F B) (continuous_targetProjection F B σ) A a)
          (fun x => (schemeCompactEquiv F B σ A x.val (J x)).isIntertwining' a) χ }
  let M (χ : unramifiedCharacters (schemeNorms F B)) :=
    (schemeCompactEquiv F B σ A χ).symm (glob χ)
  have hM (χ : Ω) : M χ.val = bs.val χ.val • J χ := by
    apply (schemeCompactEquiv F B σ A χ.val).injective
    rw [show schemeCompactEquiv F B σ A χ.val (M χ.val) = glob χ.val
      from LinearEquiv.apply_symm_apply _ _, map_smul]
    apply Representation.IntertwiningMap.ext
    exact q.clears χ
  obtain ⟨L, hL⟩ := exists_sourceChartRetraction F B π
  let chartNum : ParameterCharacter T (Fin B.length) → CompactChart T B π →ₗ[ℂ]
      CompactChart T (permutedShape B σ) (permutedBlocks σ π) := fun χ =>
    (targetChartMap F B σ π).comp ((q.numerator (schemeParameterMap F B χ)).comp L)
  have hchartPoly : IsPolynomialOperatorOn Set.univ (fun χ => chartNum χ.val) :=
    IsPolynomialOperatorOn.pullback (fun χ _ => Set.mem_univ _)
      ((q.polynomial.precomp L).postcomp (targetChartMap F B σ π))
  let num := fun s : Fin B.length → ℂ => alignSchemeIntertwiner F B σ π s (M (χs s))
  have hchart (s : Fin B.length → ℂ) (f : induced T B π s) :
      compactRestriction (num s f) = chartNum (parameterPoint T s) (compactRestriction f) := by
    let f₀ := schemeSourceBridge F B π s f
    let S := schemeSourceRestriction F B A (χs s)
    let R := schemeTargetRestriction F B σ A (χs s)
    have hsource : L (compactRestriction f) = S f₀ :=
      (congrArg L (sourceChartInclusion_restriction F B π s f)).symm.trans (hL (S f₀))
    have hcompact :
        (schemeCompactEquiv F B σ A (χs s) (M (χs s))).toLinearMap = q.numerator (χs s) :=
      congrArg Representation.IntertwiningMap.toLinearMap (LinearEquiv.apply_symm_apply _ _)
    have hres : q.numerator (χs s) (S f₀) = R (M (χs s) f₀) := by
      rw [← hcompact]
      change R (M (χs s) (S.symm (S f₀))) = _
      rw [LinearEquiv.symm_apply_apply]
    calc
      compactRestriction (num s f) = targetChartMap F B σ π (R (M (χs s) f₀)) :=
        (targetChartMap_restriction F B σ π s (M (χs s) f₀)).symm
      _ = chartNum (parameterPoint T s) (compactRestriction f) := by
        change _ = targetChartMap F B σ π (q.numerator (χs s) (L (compactRestriction f)))
        rw [hsource, hres]
  let P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ) :=
    ⟨den, ⟨s₀, hc₁ s₀ fun ij hij => (le_max_right _ _).trans_lt (hs₀ ij hij)⟩,
      chartNum, hchartPoly, num, hchart⟩
  refine ⟨P, ⟨c, fun s hs => ?_⟩, rfl⟩
  let χ : Ω := ⟨χs s, hΩ s hs⟩
  have hden : bs.val χ.val = P.denAt s := by
    rw [hbs]
    change b.val (schemeCharacterEquiv F B (schemeParameterMap F B (parameterPoint T s))) = _
    rw [schemeCharacterEquiv_schemeParameterMap]
    rfl
  have hreg : P.denAt s ≠ 0 := by
    rw [← hden]
    exact q.denominator_nonzero χ
  refine ⟨hreg, ?_⟩
  let transport := alignSchemeIntertwiner F B σ π s
  have hnum : P.num s = P.denAt s • transport (J χ) := by
    change transport (M χ.val) = _
    exact (congrArg transport (hM χ)).trans <|
      (map_smul transport (bs.val χ.val) (J χ)).trans <|
        congrArg (fun a : ℂ => a • transport (J χ)) hden
  have hvalue : P.value s = transport (J χ) := by
    change (P.denAt s)⁻¹ • P.num s = transport (J χ)
    calc
      _ = (P.denAt s)⁻¹ • (P.denAt s • transport (J χ)) :=
        congrArg (fun N => (P.denAt s)⁻¹ • N) hnum
      _ = transport (J χ) := inv_complex_smul_smul hreg (transport (J χ))
  rw [hvalue]
  apply isIntertwiningIntegral_alignSchemeIntertwiner F B σ π s μF (J χ)
  intro f
  exact fullSourceIntertwiner_spec B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) _ (inversionMeasure T B μF σ) μV μI hqν
    (B.isClosed_leviSubgroup F.Carrier) (squaredModulusCompatibility F B σ)
    (domain_twist_eq_top F B σ μF μV μI hqν A hadm D hcoeff χ.2.1) f

end Langlands.NormalizedIntertwining.Unnormalized
