import Langlands.Representation.Plancherel.DynamicCommonLeviPairNormIdentity
import Langlands.Representation.Plancherel.RationalUnitaryNormPoleClearing
import Langlands.Representation.Plancherel.RationalUnitaryClearingCriterion
import Langlands.Representation.Plancherel.RationalRankOneOperatorDenominator

/-! # Common pole clearing for the two operators of a common-Levi pair -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviPairPoleClearing

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual DynamicCommonLeviPairNormIdentity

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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Borel structure on the literal Levi. -/
local instance pairClearLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance pairClearLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance pairClearLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance pairClearLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance pairClearRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance pairClearRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance pairClearRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance pairClearRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance pairClearIntersectionMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance pairClearIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance pairClearQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance pairClearQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (QuotientSpace (U := radical ψ) (radical ψ')) := ⟨rfl⟩


/-! ### The compact picture as a normed space -/

section Model

universe uG

variable {Γ : Type uG} [Group Γ] [TopologicalSpace Γ]
  [LocallyCompactSpace Γ] [NonarchimedeanGroup Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ]
  {P M U : Subgroup Γ} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
  (A : SmoothRep.{0, uG, uV} ℂ M) (b : InvariantPositiveForm A.representation)

set_option linter.unusedVariables false in
/-- The compact picture, normed by its compact Hermitian pairing. -/
@[nolint unusedArguments]
def CompactPictureNormed (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup Γ)
    (hK : IsCompact (K : Set Γ)) (A : SmoothRep.{0, uG, uV} ℂ M)
    (b : InvariantPositiveForm A.representation) : Type _ :=
  CompactInductionPicture h K A

instance : AddCommGroup (CompactPictureNormed h K hK A b) :=
  inferInstanceAs (AddCommGroup (CompactInductionPicture h K A))

instance : Module ℂ (CompactPictureNormed h K hK A b) :=
  inferInstanceAs (Module ℂ (CompactInductionPicture h K A))

instance compactPictureNormedCore : InnerProductSpace.Core ℂ (CompactPictureNormed h K hK A b) :=
  compactPictureInnerCore h K hK A b

instance : NormedAddCommGroup (CompactPictureNormed h K hK A b) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (CompactPictureNormed h K hK A b) :=
  InnerProductSpace.ofCore (compactPictureInnerCore h K hK A b).toCore

/-- The identity map into the normed model. -/
def toNormed : CompactInductionPicture h K A ≃ₗ[ℂ] CompactPictureNormed h K hK A b :=
  LinearEquiv.refl ℂ _

omit [LocallyCompactSpace Γ] [SecondCountableTopology Γ] in
/-- The squared norm is the absolute value of the compact Hermitian pairing. -/
theorem norm_toNormed_sq (w : CompactInductionPicture h K A) :
    ‖toNormed h K hK A b w‖ ^ 2 = ‖compactPictureHermitianPairing h K hK A b w w‖ := by
  obtain ⟨r, hr, he⟩ := compactPictureHermitianPairing_self h K hK A b w
  change Real.sqrt (RCLike.re (compactPictureHermitianPairing h K hK A b w w)) ^ 2 = _
  rw [he, Real.sq_sqrt (by simpa using hr)]
  simp [abs_of_nonneg hr]

omit [LocallyCompactSpace Γ] [SecondCountableTopology Γ] in
/-- Scaling both arguments of the pairing scales it by the squared absolute value. -/
theorem norm_pairing_smul (c : ℂ) (w : CompactInductionPicture h K A) :
    ‖compactPictureHermitianPairing h K hK A b (c • w) (c • w)‖ =
      ‖c‖ ^ 2 * ‖compactPictureHermitianPairing h K hK A b w w‖ := by
  have h1 : compactPictureHermitianPairing h K hK A b (c • w) (c • w) =
      starRingEnd ℂ c * (c * compactPictureHermitianPairing h K hK A b w w) := by
    have hl : compactPictureHermitianPairing h K hK A b (c • w) (c • w) =
        starRingEnd ℂ c * compactPictureHermitianPairing h K hK A b w (c • w) :=
      (compactPictureInnerCore h K hK A b).smul_left w (c • w) c
    rw [hl, compactPictureHermitianPairing_smul_right]
  rw [h1, norm_mul, norm_mul, Complex.norm_conj]
  ring

end Model

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "h₀" => commonDecomposition χ ψ hψ
set_option hygiene false in
local notation "h₁" => commonDecomposition χ ψ' hψ'
set_option hygiene false in
local notation "hνχ" =>
  (fun a => (normCharacters_continuous χ a).comp (parameterHomeomorph χ).symm.continuous)

variable (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hbot : radical ψ ⊓ radical ψ' = ⊥)
  (hrec : ∀ m : levi χ,
    HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
        (h₀).levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
        (h₁).levi_le_normalizer m = 1)
  (hδ : SquaredModulusCompatibility (h₀) (radical_isClosed ψ) (h₁) (radical_isClosed ψ'))
  (hδ' : SquaredModulusCompatibility (h₁) (radical_isClosed ψ') (h₀) (radical_isClosed ψ))


set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
set_option hygiene false in
local notation "Xχ" => unramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "Uχ" => unitaryUnramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "uy" => unitaryToUnramified (parameterScheme χ) y

set_option maxHeartbeats 3200000 in
include hG hψK hψ'K hbot hrec in
/-- **The norm identities of a unitary pair.** In the setting of `exists_pairPoleClearing`
there is a dense set of unitary parameters where `n`, the two continuation denominators and the
two presentation denominators are nonzero, and where both presentation numerators satisfy the
norm identity `|n| ‖N v‖² = |d| |b|² (v, v)` in the normed models. -/
theorem exists_pairNormIdentities
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (Y : SmoothRep.{0, u, uV} ℂ (levi χ)) (hY : Y.IsAdmissible)
    (bY : InvariantPositiveForm Y.representation)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    {D₁ D₂ : Set Xχ} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty)
    (hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    (pres₁ : RationalOperatorPolePresentation Lχ p₁.denominator p₁.numerator)
    (pres₂ : RationalOperatorPolePresentation Lχ p₂.denominator p₂.numerator)
    (a b : Rχ) (hb : b ≠ 0)
    (hscalar : ∀ (y : Xχ) (hy₁ : y ∈ p₁.regularRegion) (hy₂ : y ∈ p₂.regularRegion),
      b.val y ≠ 0 →
        (p₂.continuedOperator ⟨y, hy₂⟩).comp (p₁.continuedOperator ⟨y, hy₁⟩) =
            (a.val y / b.val y) • LinearMap.id ∧
          (p₁.continuedOperator ⟨y, hy₁⟩).comp (p₂.continuedOperator ⟨y, hy₂⟩) =
            (a.val y / b.val y) • LinearMap.id)
    (n d : Rχ) (hd : ∀ y : Uχ, d.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0)
    (hnd : n * a = d * b) :
    ∃ D : Set Uχ, Dense D ∧
      (∀ y ∈ D, n.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0 ∧
        pres₁.denominator.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0 ∧
        pres₂.denominator.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0) ∧
      (∀ y ∈ D, ∀ v : CompactInductionPicture (h₀) K Y,
        ‖n.val (unitaryToUnramified (parameterScheme χ) y)‖ *
            ‖toNormed (h₁) K hK Y bY
              (pres₁.numerator (unitaryToUnramified (parameterScheme χ) y) v)‖ ^ 2 =
          1 * ‖d.val (unitaryToUnramified (parameterScheme χ) y)‖ *
            ‖pres₁.denominator.val (unitaryToUnramified (parameterScheme χ) y)‖ ^ 2 *
              ‖compactPictureHermitianPairing (h₀) K hK Y bY v v‖) ∧
      (∀ y ∈ D, ∀ w : CompactInductionPicture (h₁) K Y,
        ‖n.val (unitaryToUnramified (parameterScheme χ) y)‖ *
            ‖toNormed (h₀) K hK Y bY
              (pres₂.numerator (unitaryToUnramified (parameterScheme χ) y) w)‖ ^ 2 =
          1 * ‖d.val (unitaryToUnramified (parameterScheme χ) y)‖ *
            ‖pres₂.denominator.val (unitaryToUnramified (parameterScheme χ) y)‖ ^ 2 *
              ‖compactPictureHermitianPairing (h₁) K hK Y bY w w‖) := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  let := rationalUnramifiedRegularFunctions_isDomain Lχ hp hL
  let e₁ := toNormed (h₁) K hK Y bY
  let e₀ := toNormed (h₀) K hK Y bY
  -- nonvanishing of the relevant denominators
  have hden_ne {c : Rχ} (y : Xχ) (hy : c.val y ≠ 0) : c ≠ 0 := by
    rintro rfl
    exact hy rfl
  obtain ⟨y₁, hy₁⟩ := hne₁
  obtain ⟨y₂, hy₂⟩ := hne₂
  have hp₁ : p₁.denominator ≠ 0 := hden_ne y₁ (p₁.denominator_nonzero ⟨y₁, hD₁Ω hy₁⟩)
  have hp₂ : p₂.denominator ≠ 0 := hden_ne y₂ (p₂.denominator_nonzero ⟨y₂, hD₂Ω hy₂⟩)
  have hpres_ne {c : Rχ} (f : RationalUnitaryPoleFactorization Lχ c) : c ≠ 0 := by
    rw [f.factorization]
    refine mul_ne_zero ?_ (hden_ne _ (f.remainder_nonzero 1))
    change (f.poles.map (fun r => r.factor Lχ)).prod ≠ 0
    apply List.prod_ne_zero
    intro h0
    obtain ⟨r, -, hr⟩ := List.mem_map.mp h0
    exact r.factor_ne_zero Lχ hL hr
  have hd0 : d ≠ 0 := hden_ne _ (hd 1)
  have hn0 : n ≠ 0 := by
    intro hn
    have h := hnd
    rw [hn, zero_mul] at h
    exact mul_ne_zero hd0 hb h.symm
  let P := n * b * p₁.denominator * p₂.denominator * pres₁.denominator * pres₂.denominator
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hb)
    hp₁) hp₂) (hpres_ne pres₁.factors)) (hpres_ne pres₂.factors)
  let D : Set Uχ := {y | P.val uy ≠ 0}
  have hD : Dense D := ActualCommonLeviV3.dense_rationalUnitaryRegularRestriction_ne_zero Lχ hL P hP
  have hPz (y : Uχ) (hy : y ∈ D) :
      n.val uy ≠ 0 ∧ b.val uy ≠ 0 ∧ p₁.denominator.val uy ≠ 0 ∧ p₂.denominator.val uy ≠ 0 ∧
        pres₁.denominator.val uy ≠ 0 ∧ pres₂.denominator.val uy ≠ 0 := by
    have h : P.val uy ≠ 0 := hy
    simp only [P, Subalgebra.coe_mul, Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  -- the norm identities on `D`
  have hself (y : Uχ) : unramifiedConjInv (normCharacters χ) uy = uy :=
    unramifiedConjInv_eq_self_of_mem_unitary (normCharacters χ) y.property
  have hscal_norm (y : Uχ) (hy : y ∈ D) :
      ‖n.val uy‖ * ‖a.val uy / b.val uy‖ = ‖d.val uy‖ := by
    have hbz := (hPz y hy).2.1
    have he := congrArg (fun t : Rχ => t.val uy) hnd
    change n.val uy * a.val uy = d.val uy * b.val uy at he
    rw [norm_div, ← mul_div_assoc, ← norm_mul, he, norm_mul, mul_div_assoc,
      div_self (norm_ne_zero_iff.mpr hbz), mul_one]
  refine ⟨D, hD, fun y hy => ⟨(hPz y hy).1, (hPz y hy).2.2.2.2.1, (hPz y hy).2.2.2.2.2⟩,
    fun y hy v => ?_, fun y hy w => ?_⟩
  · obtain ⟨-, hbz, h₁z, h₂z, hq₁, -⟩ := hPz y hy
    have hr₁ : uy ∈ p₁.regularRegion := h₁z
    have hr₂ : uy ∈ p₂.regularRegion := h₂z
    have hs := (hscalar uy hr₁ hr₂ hbz).1
    have hnorm := continuedOperator_pairing_self χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot hrec hδ
      hδ' hKsplit hK'split Y hY bY p₁ p₂ hD₁ ⟨y₁, hy₁⟩ hD₁Ω (hself y) hr₁ hr₂ _ hs v
    have hnum : pres₁.numerator uy v =
        pres₁.denominator.val uy • p₁.continuedOperator ⟨uy, hr₁⟩ v := by
      have hc := LinearMap.congr_fun (pres₁.cross uy) v
      simp only [LinearMap.smul_apply] at hc
      change pres₁.numerator uy v =
        pres₁.denominator.val uy • ((p₁.denominator.val uy)⁻¹ • p₁.numerator uy v)
      rw [smul_comm, ← hc, smul_smul, inv_mul_cancel₀ h₁z, one_smul]
    change ‖n.val uy‖ * ‖e₁ (pres₁.numerator uy v)‖ ^ 2 = _
    rw [norm_toNormed_sq, hnum, norm_pairing_smul, hnorm, norm_mul, ← hscal_norm y hy]
    ring
  · obtain ⟨-, hbz, h₁z, h₂z, -, hq₂⟩ := hPz y hy
    have hr₁ : uy ∈ p₁.regularRegion := h₁z
    have hr₂ : uy ∈ p₂.regularRegion := h₂z
    have hs := (hscalar uy hr₁ hr₂ hbz).2
    have hnorm := continuedOperator_pairing_self χ hG K hK ψ' hψ' hψ'K ψ hψ hψK
      ((inf_comm _ _).trans hbot) (fun m => (mul_comm _ _).trans (hrec m)) hδ' hδ
      hK'split hKsplit Y hY bY p₂ p₁ hD₂ ⟨y₂, hy₂⟩ hD₂Ω (hself y) hr₂ hr₁ _ hs w
    have hnum : pres₂.numerator uy w =
        pres₂.denominator.val uy • p₂.continuedOperator ⟨uy, hr₂⟩ w := by
      have hc := LinearMap.congr_fun (pres₂.cross uy) w
      simp only [LinearMap.smul_apply] at hc
      change pres₂.numerator uy w =
        pres₂.denominator.val uy • ((p₂.denominator.val uy)⁻¹ • p₂.numerator uy w)
      rw [smul_comm, ← hc, smul_smul, inv_mul_cancel₀ h₂z, one_smul]
    change ‖n.val uy‖ * ‖e₀ (pres₂.numerator uy w)‖ ^ 2 = _
    rw [norm_toNormed_sq, hnum, norm_pairing_smul, hnorm, norm_mul, ← hscal_norm y hy]
    ring

set_option maxHeartbeats 3200000 in
include hG hψK hψ'K hbot hrec in
/-- **One root product clears both operators of a unitary pair** (Waldspurger VI.4.1(ii),
p. 312, by the argument of V.2.3). Let `Y` be admissible with an invariant positive definite
form, `K` stable under both Levi projections, and `p₁`, `p₂` full-domain continuations of the
compact integrals from `P(ψ)` to `P(ψ')` and back, with unitary pole presentations. Suppose both
continued round trips equal the scalar `a / b` wherever `p₁`, `p₂` and `b` are regular, and let
`n / d` present `b / a` with `d` free of unitary zeros. Then a single product `Q` of unitary
basis-coordinate roots clears the unitary poles of both presentations (the cleared quotients
have the presentation remainders, free of unitary zeros, as denominators), `Q²` divides `n`, and
`|Q|² |d| ≤ C |n|` at every unitary parameter. -/
theorem exists_pairPoleClearing
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (Y : SmoothRep.{0, u, uV} ℂ (levi χ)) (hY : Y.IsAdmissible)
    (bY : InvariantPositiveForm Y.representation)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    {D₁ D₂ : Set Xχ} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty)
    (hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    (pres₁ : RationalOperatorPolePresentation Lχ p₁.denominator p₁.numerator)
    (pres₂ : RationalOperatorPolePresentation Lχ p₂.denominator p₂.numerator)
    (a b : Rχ) (hb : b ≠ 0)
    (hscalar : ∀ (y : Xχ) (hy₁ : y ∈ p₁.regularRegion) (hy₂ : y ∈ p₂.regularRegion),
      b.val y ≠ 0 →
        (p₂.continuedOperator ⟨y, hy₂⟩).comp (p₁.continuedOperator ⟨y, hy₁⟩) =
            (a.val y / b.val y) • LinearMap.id ∧
          (p₁.continuedOperator ⟨y, hy₁⟩).comp (p₂.continuedOperator ⟨y, hy₂⟩) =
            (a.val y / b.val y) • LinearMap.id)
    (n d : Rχ) (hd : ∀ y : Uχ, d.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0)
    (hnd : n * a = d * b)
    (v₀ : CompactInductionPicture (h₀) K Y) (hv₀ : v₀ ≠ 0) :
    ∃ (qs : List (RationalUnitaryBasisPole Lχ))
      (N₁ : Xχ → CompactInductionPicture (h₀) K Y →ₗ[ℂ] CompactInductionPicture (h₁) K Y)
      (N₂ : Xχ → CompactInductionPicture (h₁) K Y →ₗ[ℂ] CompactInductionPicture (h₀) K Y),
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      (∀ z, pres₁.factors.remainder.val z • (rationalUnitaryPoleProduct Lχ qs).val z •
        pres₁.numerator z = pres₁.denominator.val z • N₁ z) ∧
      (∀ z, pres₂.factors.remainder.val z • (rationalUnitaryPoleProduct Lχ qs).val z •
        pres₂.numerator z = pres₂.denominator.val z • N₂ z) ∧
      rationalUnitaryPoleProduct Lχ qs ^ 2 ∣ n ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Uχ,
        ‖(rationalUnitaryPoleProduct Lχ qs).val (unitaryToUnramified (parameterScheme χ) y)‖ ^ 2 *
            ‖d.val (unitaryToUnramified (parameterScheme χ) y)‖ ≤
          C * ‖n.val (unitaryToUnramified (parameterScheme χ) y)‖ := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let e₁ := toNormed (h₁) K hK Y bY
  let e₀ := toNormed (h₀) K hK Y bY
  let M₁ : Xχ → CompactInductionPicture (h₀) K Y →ₗ[ℂ] CompactPictureNormed (h₁) K hK Y bY :=
    fun z => e₁.toLinearMap ∘ₗ pres₁.numerator z
  let M₂ : Xχ → CompactInductionPicture (h₁) K Y →ₗ[ℂ] CompactPictureNormed (h₀) K hK Y bY :=
    fun z => e₀.toLinearMap ∘ₗ pres₂.numerator z
  have hM₁ : IsPolynomialOperatorOn Set.univ (fun z => M₁ z.val) :=
    fun v => (pres₁.polynomial v).linearMap e₁.toLinearMap
  have hM₂ : IsPolynomialOperatorOn Set.univ (fun z => M₂ z.val) :=
    fun v => (pres₂.polynomial v).linearMap e₀.toLinearMap
  obtain ⟨D, hD, hDz, hid₁, hid₂⟩ := exists_pairNormIdentities χ hG K hK ψ hψ hψK ψ' hψ' hψ'K
    hbot hrec hδ hδ' hKsplit hK'split Y hY bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω pres₁ pres₂
    a b hb hscalar n d hd hnd
  -- the first family
  obtain ⟨qs, N₁, hN₁, hclear₁, hdiv⟩ := exists_unitaryPoleClearing_of_normIdentity Lχ hL M₁ hM₁
    pres₁.denominator pres₁.factors n d 1 zero_le_one
    (fun v => ‖compactPictureHermitianPairing (h₀) K hK Y bY v v‖) (fun v => norm_nonneg _)
    D hD (fun y hy => (hDz y hy).2.1) hid₁
  -- the second family
  have hv₀pos : 0 < ‖compactPictureHermitianPairing (h₀) K hK Y bY v₀ v₀‖ :=
    norm_pos_iff.mpr (compactPictureHermitianPairing_self_ne_zero (h₀) K hK Y bY hv₀)
  obtain ⟨N₂, hN₂, hclear₂⟩ := exists_unitaryPoleClearing_of_comparison Lχ hL M₁
    pres₁.denominator (rationalUnitaryPoleProduct Lχ qs) pres₁.factors.remainder
    pres₁.factors.remainder_nonzero N₁ hN₁ hclear₁ n d 1 one_pos
    (fun v => ‖compactPictureHermitianPairing (h₀) K hK Y bY v v‖) v₀ hv₀pos M₂ hM₂
    pres₂.denominator pres₂.factors 1 zero_le_one
    (fun w => ‖compactPictureHermitianPairing (h₁) K hK Y bY w w‖) (fun w => norm_nonneg _)
    D hD (fun y hy => (hDz y hy).2.1) hd (fun y hy => hid₁ y hy v₀) hid₂
  -- the density bound
  have hbound := exists_sq_bound_of_clearing Lχ hL M₁ pres₁.denominator
    (rationalUnitaryPoleProduct Lχ qs) pres₁.factors.remainder
    pres₁.factors.remainder_nonzero N₁ hN₁ hclear₁ n d 1 one_pos
    (fun v => ‖compactPictureHermitianPairing (h₀) K hK Y bY v v‖) v₀ hv₀pos
    D hD (fun y hy => (hDz y hy).2.1) (fun y hy => hid₁ y hy v₀)
  refine ⟨qs, fun z => e₁.symm.toLinearMap ∘ₗ N₁ z, fun z => e₀.symm.toLinearMap ∘ₗ N₂ z,
    fun v => (hN₁ v).linearMap e₁.symm.toLinearMap,
    fun w => (hN₂ w).linearMap e₀.symm.toLinearMap, fun z => ?_, fun z => ?_, hdiv, hbound⟩
  · exact LinearMap.ext fun v => LinearMap.congr_fun (hclear₁ z) v
  · exact LinearMap.ext fun w => LinearMap.congr_fun (hclear₂ z) w

set_option maxHeartbeats 3200000 in
include hG hψK hψ'K hbot hrec in
/-- **A given root product clears both operators of a unitary pair.** In the setting of
`exists_pairPoleClearing`, let `Q` be a regular function with `|Q|² |d| ≤ C |n|` at every
unitary parameter. Then `Q` clears the unitary poles of both presentations: the cleared
quotients have the presentation remainders, free of unitary zeros, as denominators. -/
theorem exists_pairPoleClearing_of_sqBound
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (Y : SmoothRep.{0, u, uV} ℂ (levi χ)) (hY : Y.IsAdmissible)
    (bY : InvariantPositiveForm Y.representation)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    {D₁ D₂ : Set Xχ} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty)
    (hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    (pres₁ : RationalOperatorPolePresentation Lχ p₁.denominator p₁.numerator)
    (pres₂ : RationalOperatorPolePresentation Lχ p₂.denominator p₂.numerator)
    (a b : Rχ) (hb : b ≠ 0)
    (hscalar : ∀ (y : Xχ) (hy₁ : y ∈ p₁.regularRegion) (hy₂ : y ∈ p₂.regularRegion),
      b.val y ≠ 0 →
        (p₂.continuedOperator ⟨y, hy₂⟩).comp (p₁.continuedOperator ⟨y, hy₁⟩) =
            (a.val y / b.val y) • LinearMap.id ∧
          (p₁.continuedOperator ⟨y, hy₁⟩).comp (p₂.continuedOperator ⟨y, hy₂⟩) =
            (a.val y / b.val y) • LinearMap.id)
    (n d : Rχ) (hd : ∀ y : Uχ, d.val (unitaryToUnramified (parameterScheme χ) y) ≠ 0)
    (hnd : n * a = d * b) (Q : Rχ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ y : Uχ,
      ‖Q.val (unitaryToUnramified (parameterScheme χ) y)‖ ^ 2 *
          ‖d.val (unitaryToUnramified (parameterScheme χ) y)‖ ≤
        C * ‖n.val (unitaryToUnramified (parameterScheme χ) y)‖) :
    ∃ (N₁ : Xχ → CompactInductionPicture (h₀) K Y →ₗ[ℂ] CompactInductionPicture (h₁) K Y)
      (N₂ : Xχ → CompactInductionPicture (h₁) K Y →ₗ[ℂ] CompactInductionPicture (h₀) K Y),
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      (∀ z, pres₁.factors.remainder.val z • Q.val z • pres₁.numerator z =
        pres₁.denominator.val z • N₁ z) ∧
      (∀ z, pres₂.factors.remainder.val z • Q.val z • pres₂.numerator z =
        pres₂.denominator.val z • N₂ z) := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let e₁ := toNormed (h₁) K hK Y bY
  let e₀ := toNormed (h₀) K hK Y bY
  let M₁ : Xχ → CompactInductionPicture (h₀) K Y →ₗ[ℂ] CompactPictureNormed (h₁) K hK Y bY :=
    fun z => e₁.toLinearMap ∘ₗ pres₁.numerator z
  let M₂ : Xχ → CompactInductionPicture (h₁) K Y →ₗ[ℂ] CompactPictureNormed (h₀) K hK Y bY :=
    fun z => e₀.toLinearMap ∘ₗ pres₂.numerator z
  have hM₁ : IsPolynomialOperatorOn Set.univ (fun z => M₁ z.val) :=
    fun v => (pres₁.polynomial v).linearMap e₁.toLinearMap
  have hM₂ : IsPolynomialOperatorOn Set.univ (fun z => M₂ z.val) :=
    fun v => (pres₂.polynomial v).linearMap e₀.toLinearMap
  obtain ⟨D, hD, hDz, hid₁, hid₂⟩ := exists_pairNormIdentities χ hG K hK ψ hψ hψK ψ' hψ' hψ'K
    hbot hrec hδ hδ' hKsplit hK'split Y hY bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω pres₁ pres₂
    a b hb hscalar n d hd hnd
  obtain ⟨N₁, hN₁, hclear₁⟩ := exists_unitaryPoleClearing_of_sqBound Lχ hL Q n d C hC hbound
    M₁ hM₁ pres₁.denominator pres₁.factors 1 zero_le_one
    (fun v => ‖compactPictureHermitianPairing (h₀) K hK Y bY v v‖) (fun v => norm_nonneg _)
    D hD (fun y hy => (hDz y hy).1) hid₁
  obtain ⟨N₂, hN₂, hclear₂⟩ := exists_unitaryPoleClearing_of_sqBound Lχ hL Q n d C hC hbound
    M₂ hM₂ pres₂.denominator pres₂.factors 1 zero_le_one
    (fun w => ‖compactPictureHermitianPairing (h₁) K hK Y bY w w‖) (fun w => norm_nonneg _)
    D hD (fun y hy => (hDz y hy).1) hid₂
  refine ⟨fun z => e₁.symm.toLinearMap ∘ₗ N₁ z, fun z => e₀.symm.toLinearMap ∘ₗ N₂ z,
    fun v => (hN₁ v).linearMap e₁.symm.toLinearMap,
    fun w => (hN₂ w).linearMap e₀.symm.toLinearMap, fun z => ?_, fun z => ?_⟩
  · exact LinearMap.ext fun v => LinearMap.congr_fun (hclear₁ z) v
  · exact LinearMap.ext fun w => LinearMap.congr_fun (hclear₂ z) w

end Langlands.Plancherel.DynamicCommonLeviPairPoleClearing
