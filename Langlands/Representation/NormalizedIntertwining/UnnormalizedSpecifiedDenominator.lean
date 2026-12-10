import Langlands.Representation.NormalizedIntertwining.UnnormalizedRegionContinuation

/-! # Presentations with a specified compact denominator -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Aubert.General GroupScheme AlgebraicGeometry.PointTopology
open Plancherel Plancherel.StandardIntertwining Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance specifiedFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance specifiedFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance specifiedFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance specifiedFieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance specifiedFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance specifiedGLLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance specifiedGLNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

local instance specifiedLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance specifiedLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance specifiedLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance
local instance specifiedLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local notation "U₀" => B.unipotentSubgroup F.Carrier
local notation "V" => targetRadical F B σ
set_option quotPrecheck false in
local notation "QV" => QuotientSpace (U := U₀) V
local instance specifiedTargetMeasurable : MeasurableSpace V := borel _
local instance specifiedTargetBorel : BorelSpace V := ⟨rfl⟩
local instance specifiedIntersectionMeasurable : MeasurableSpace ((U₀).subgroupOf V) := borel _
local instance specifiedIntersectionBorel : BorelSpace ((U₀).subgroupOf V) := ⟨rfl⟩
local instance specifiedQuotientMeasurable : MeasurableSpace QV := borel _
local instance specifiedQuotientBorel : BorelSpace QV := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] (μF : Measure F.Carrier)
  (μV : Measure (targetRadical F B σ))
  (μI : Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
  [IsHaarMeasure μV] [μV.Regular] [IsMulRightInvariant μV]
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible _ μV μI
    (inversionMeasure F.canonicalTopologicalData B μF σ))

local notation "Xχ" => unramifiedCharacters (leviNorms F B)

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- A polynomial multiple of the compact integral on an open region yields
a rational presentation with the specified multiplier as denominator. -/
def UnnormalizedSpecifiedDenominatorStatement : Prop :=
  ∀ (π : Blocks.{uF, uV} T B) (Ω : Set Xχ), IsOpen Ω →
    (∃ s, parameterMap F B (parameterPoint T s) ∈ Ω) →
    ∀ (b : unramifiedRegularFunctions (leviNorms F B)), (∀ χ : Ω, b.val χ.val ≠ 0) →
    let A := embeddedInducing T B π 0
    ∀ (hfull : ∀ χ ∈ Ω, domain B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) V
        (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
        (inversionMeasure T B μF σ) = ⊤),
    IsPolynomialOperatorOn Ω (fun χ =>
      b.val χ.val • unnormalizedCompactOperator F B σ μF μV μI hqν A χ.val (hfull χ.val χ.2)) →
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      P.den = parameterRegular F B b ∧
      ∀ s, parameterMap F B (parameterPoint T s) ∈ Ω →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μF σ π s (P.value s)

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 1500 in
theorem exists_presentation_with_compact_denominator :
    UnnormalizedSpecifiedDenominatorStatement.{uF, uV} F B σ μF μV μI hqν := by
  intro π Ω hΩ hne b hb A hfull hpoly
  let e := leviPointEquiv F B
  let Ωs := schemeRegion F B Ω
  let bₛ := (unramifiedRegularFunctionsEquiv e (schemeNorms F B)).symm b
  let C := fun χ : Ω => unnormalizedCompactOperator F B σ μF μV μI hqν A χ.val (hfull χ.val χ.2)
  let Cs := fun χ : Ωs => C (unramifiedParameterPreimageEquiv e (schemeNorms F B) Ω χ)
  have hs : IsOpen Ωs := isOpen_schemeRegion F B Ω hΩ
  have hns : Ωs.Nonempty := nonempty_schemeRegion F B Ω (by
    obtain ⟨s, hs⟩ := hne
    exact ⟨_, hs⟩)
  have hbeq (χ : Ωs) :
      bₛ.val χ.val = b.val (unramifiedParameterPreimageEquiv e (schemeNorms F B) Ω χ).val :=
    unramifiedRegularFunctionsEquiv_symm_apply e (schemeNorms F B) b χ.val
  have hbₛ (χ : Ωs) : bₛ.val χ.val ≠ 0 :=
    (hbeq χ).symm ▸ hb (unramifiedParameterPreimageEquiv e (schemeNorms F B) Ω χ)
  have hpₛ : IsPolynomialOperatorOn Ωs (fun χ => bₛ.val χ.val • Cs χ) := by
    rw [show (fun χ : Ωs => bₛ.val χ.val • Cs χ) =
        (fun χ : Ωs => b.val (unramifiedParameterPreimageEquiv e (schemeNorms F B) Ω χ).val • Cs χ)
      from funext (fun χ => congrArg (· • Cs χ) (hbeq χ))]
    exact (isPolynomialOperatorOn_transport_iff e (schemeNorms F B) Ω
      (fun χ => b.val χ.val • C χ)).mpr hpoly
  let Ls := leviScheme F B
  let hc := continuous_leviValuationImageProjection F B
  let hr := leviScheme_isConnectedReductive F B
  let N := polynomialOperatorExtension Ls hc hr hs hns subset_rfl _ hpₛ
  let pd : RationalOperatorContinuationData Ωs Cs :=
    ⟨bₛ, hbₛ, N,
      polynomialOperatorExtension_polynomial Ls hc hr hs hns subset_rfl _ hpₛ,
      polynomialOperatorExtension_agrees Ls hc hr hs hns subset_rfl _ hpₛ⟩
  let J := regionIntertwiner F B σ μF μV μI hqν A Ω hfull
  let Nc (χ : unramifiedCharacters (schemeNorms F B)) :
      (schemeSourceCompactRep F B A χ).IntertwiningMap (schemeTargetCompactRep F B σ A χ) :=
    { toLinearMap := pd.numerator χ
      isIntertwining' := fun g =>
        rationalOperatorContinuation_numerator_commutes Ls hc hr hs hns subset_rfl Cs pd
          (fun ψ => schemeSourceCompactRep F B A ψ g) (fun ψ => schemeTargetCompactRep F B σ A ψ g)
          (unramifiedCompactRepresentation_transport_polynomial B.generalSemidirectDecomposition
            (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
            (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
            (exists_parabolic_mul_compactOpen F B) e (schemeNorms F B)
            (continuous_schemeNorms F B) (continuous_sourceProjection F B) A g)
          (unramifiedCompactRepresentation_transport_polynomial (targetDecomposition F B σ)
            (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
            (compactOpen F (m + 1)) (isClosed_targetParabolic F B σ) (isCompact_compactOpen F (m + 1))
            (exists_targetParabolic_mul_compactOpen F B σ) e (schemeNorms F B)
            (continuous_schemeNorms F B) (continuous_targetProjection F B σ) A g)
          (fun ψ => ((schemeCompactEquiv F B σ A ψ.val) (J ψ)).isIntertwining' g) χ }
  obtain ⟨L, hL⟩ := exists_sourceChartRetraction F B π
  let χs := fun s : Fin B.length → ℂ => schemeParameterMap F B (parameterPoint T s)
  let den := parameterRegular F B b
  have hden (s : Fin B.length → ℂ) : regularEval T den s = bₛ.val (χs s) := by
    rw [show regularEval T den s = b.val (parameterMap F B (parameterPoint T s)) from rfl,
      show bₛ.val (χs s) = b.val (schemeCharacterEquiv F B (χs s)) from
        unramifiedRegularFunctionsEquiv_symm_apply e (schemeNorms F B) b (χs s),
      schemeCharacterEquiv_schemeParameterMap]
  have hd : ∃ s, regularEval T den s ≠ 0 := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, (hden s).symm ▸ hbₛ ⟨χs s, schemeParameterMap_mem_schemeRegion F B hs⟩⟩
  let Q : ParameterCharacter T (Fin B.length) → CompactChart T B π →ₗ[ℂ]
      CompactChart T (permutedShape B σ) (permutedBlocks σ π) := fun χ =>
    (targetChartMap F B σ π).comp ((pd.numerator (schemeParameterMap F B χ)).comp L)
  have hQ : IsPolynomialOperatorOn Set.univ (fun χ => Q χ.val) :=
    IsPolynomialOperatorOn.pullback (fun χ _ => Set.mem_univ _)
      ((pd.polynomial.precomp L).postcomp (targetChartMap F B σ π))
  let num := fun s : Fin B.length → ℂ => alignSchemeIntertwiner F B σ π s
    ((schemeCompactEquiv F B σ A (χs s)).symm (Nc (χs s)))
  have hchart (s : Fin B.length → ℂ) (f : induced T B π s) :
      compactRestriction (num s f) = Q (parameterPoint T s) (compactRestriction f) := by
    let f₀ := schemeSourceBridge F B π s f
    let S := schemeSourceRestriction F B A (χs s)
    let Jₙ := (schemeCompactEquiv F B σ A (χs s)).symm (Nc (χs s))
    have hsource : L (compactRestriction f) = S f₀ :=
      (congrArg L (sourceChartInclusion_restriction F B π s f)).symm.trans (hL (S f₀))
    have htarget :
        schemeTargetRestriction F B σ A (χs s) (Jₙ f₀) = pd.numerator (χs s) (S f₀) := by
      let E := schemeCompactEquiv F B σ A (χs s)
      have he : (E Jₙ).toLinearMap = pd.numerator (χs s) :=
        congrArg Representation.IntertwiningMap.toLinearMap (E.apply_symm_apply (Nc (χs s)))
      have he' := LinearMap.congr_fun he (S f₀)
      change schemeTargetRestriction F B σ A (χs s) (Jₙ (S.symm (S f₀))) = _ at he'
      rw [S.symm_apply_apply] at he'
      exact he'
    calc
      compactRestriction (num s f) =
          targetChartMap F B σ π (schemeTargetRestriction F B σ A (χs s) (Jₙ f₀)) :=
        (targetChartMap_restriction F B σ π s (Jₙ f₀)).symm
      _ = Q (parameterPoint T s) (compactRestriction f) := by
        rw [htarget, ← hsource]
        rfl
  let P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    ⟨den, hd, Q, hQ, num, hchart⟩
  refine ⟨P, rfl, fun s hs => ?_⟩
  let χ : Ωs := ⟨χs s, schemeParameterMap_mem_schemeRegion F B hs⟩
  have hreg : P.IsRegularAt s := by
    change regularEval T den s ≠ 0
    rw [hden]
    exact hbₛ χ
  refine ⟨hreg, ?_⟩
  let E := schemeCompactEquiv F B σ A (χs s)
  have hclear : Nc (χs s) = bₛ.val (χs s) • E (J χ) := by
    apply Representation.IntertwiningMap.ext
    exact pd.clears χ
  let c := bₛ.val (χs s)
  let transport := alignSchemeIntertwiner F B σ π s
  have hnum : num s = c • transport (J χ) := by
    calc
      num s = transport (E.symm (c • E (J χ))) :=
        congrArg (fun N => transport (E.symm N)) hclear
      _ = transport (c • J χ) :=
        congrArg transport ((map_smul E.symm c (E (J χ))).trans
          (congrArg (c • ·) (E.symm_apply_apply (J χ))))
      _ = c • transport (J χ) := map_smul transport c (J χ)
  have hvalue : P.value s = alignSchemeIntertwiner F B σ π s (J χ) := by
    change (regularEval T den s)⁻¹ • num s = transport (J χ)
    rw [hnum, hden]
    change c⁻¹ • (c • transport (J χ)) = _
    rw [smul_smul, inv_mul_cancel₀ (hbₛ χ), one_smul]
  rw [hvalue]
  apply isIntertwiningIntegral_alignSchemeIntertwiner F B σ π s μF (J χ)
  intro f
  exact fullSourceIntertwiner_spec B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) _
    (inversionMeasure T B μF σ) μV μI hqν (B.isClosed_leviSubgroup F.Carrier)
    (squaredModulusCompatibility F B σ) (hfull (schemeCharacterEquiv F B χ.val) χ.2) f

end Langlands.NormalizedIntertwining.Unnormalized
