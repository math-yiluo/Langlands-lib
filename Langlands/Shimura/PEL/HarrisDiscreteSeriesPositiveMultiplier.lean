import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacketConstruction
import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisKottwitzMatrixInfinitesimalCharacter
import Langlands.Shimura.PEL.HarrisCoefficientPlaceCharacter
import Langlands.Shimura.PEL.HarrisKottwitzMatrixCoefficientCharacter
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientIntegralWeight
import Langlands.Shimura.PEL.HarrisKottwitzHilbertTransport
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrix
import Langlands.Shimura.PEL.HarrisCompactTensorPlaceCharacter

/-! # Harris packet members when the multiplier is positive

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open Langlands.Algebra
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Extending a composite of Lie homomorphisms to enveloping algebras. -/
theorem lift_comp_lieEnvelopingMap {L₁ L₂ A : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [Ring A] [Algebra ℂ A]
    (f : L₂ →ₗ⁅ℂ⁆ A) (g : L₁ →ₗ⁅ℂ⁆ L₂) :
    UniversalEnvelopingAlgebra.lift ℂ (f.comp g) =
      (UniversalEnvelopingAlgebra.lift ℂ f).comp (LieEnvelopingEquiv.map g) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Reindexing the places sends the matrix factor at `i` to the matrix factor at `e i`. -/
theorem harrisUnitaryLiePlaceReindex_harrisMatrixPlaceLie {n : ℕ} {I J : Type*}
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    harrisUnitaryLiePlaceReindex e (harrisMatrixPlaceLie n I i Y) =
      harrisMatrixPlaceLie n J (e i) Y := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  change (Pi.single i _ : I → Matrix (Fin n) (Fin n) ℂ) (e.symm j) =
    (Pi.single (e i) _ : J → Matrix (Fin n) (Fin n) ℂ) j
  by_cases hj : j = e i
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (by rw [← h, e.apply_symm_apply]))]

section PlaceScalar

universe u v w a j h

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {n : ℕ} (D : CentralSimpleUnitaryData E F B n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {J : Type j} (e : (E →+* ℝ) ≃ J) {V : Type h}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (π : HarrisUnitaryGroup n J (e C.distinguished) →* (V →L[ℂ] V))
  (δ : HarrisUnitaryLieAlgebra n J →ₗ⁅ℂ⁆ Module.End ℂ
    (FiniteVectors.subrepresentation ((linearRepresentation π).comp
      (harrisUnitaryCompact n J (e C.distinguished)).subtype)).toSubmodule)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)
local notation "U" => HarrisUnitaryGroup n J (e d)
local notation "Ku" => harrisUnitaryCompact n J (e d)
local notation "Vᵤ" =>
  (FiniteVectors.subrepresentation ((linearRepresentation π).comp (Ku).subtype)).toSubmodule
local notation "ρᵤ" => (FiniteVectors.subrepresentation ((linearRepresentation π).comp (Ku).subtype)).toRepresentation
local notation "φ" => D.complexLieChartEquiv C
local notation "inc" => normOneLieInclusion D C
local notation "η" => harrisReindexedNormOneChart D C e hpos
local notation "δ₁" => δ.comp (harrisUnitaryLiePlaceReindex e).toLieHom

set_option maxHeartbeats 1500000 in
/-- If the representation of the positive-multiplier chart has the inverse central character
on the norm-one centre, then at every reversed matrix place each central element of
`U(𝔤𝔩_n(ℂ))` acts on its `K`-finite vectors by a scalar. -/
theorem exists_lift_harrisNormOnePlace_eq_smul
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (hπ : IsContinuousRepresentation π) (hirrπ : IsTopologicallyIrreducible π)
    (hadm : Langlands.Archimedean.IsAdmissible π Ku)
    (hGK : (harrisUnitaryStabilizerPair n J (e d)).IsGKModule ρᵤ δ)
    (hdiff : ∀ {γ : ℝ → U} {Y : HarrisUnitaryLieAlgebra n J}, IsHarrisUnitaryTangent γ Y →
      ∀ x : Vᵤ, HasDerivAt (fun t => π (γ t) (x : V)) (δ Y x : V) 0)
    (hcen : ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ₀) (x : V),
      π (η (Subtype.mk z.val hz : G₁)) x = (χ⁻¹ z : ℂ) • x)
    (i : I) (z : VermaGL.center n) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ ((δ₁).comp (harrisMatrixPlaceLie n I i)) z =
      c • 1 := by
  let : Module.Finite ℚ B := D.finite_rat
  let hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  have hcont : Continuous χ⁻¹ := (continuous_coefficientCharacter D ρ hirr χ hχ).inv
  have hderiv := hasDerivAt_positiveScalarCharacter σ₀ χ⁻¹ hcont
  let s := deriv (fun t => (χ⁻¹ (scalarCentral σ₀ (positiveRealScalarExp t).val) : ℂ)) 0
  let P := harrisNormOneRealRepresentation D C e hn hpos χ⁻¹ π s δ
    hcont hderiv hπ hirrπ hadm hGK hdiff
  have hcentre : HasCentralCharacter σ₀ P.linearAction χ⁻¹ :=
    (hasCentralCharacter_transportNormOneAction_iff σ₀ (η) χ⁻¹ π).mpr hcen
  let ev := transportNormOneFiniteEquiv D C e hn hpos χ⁻¹ π
  let adj := ev.symm.conjAlgEquiv ℂ
  have he : UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (inc)) =
      adj.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ (δ₁)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (inc))
        (UniversalEnvelopingAlgebra.ι ℂ X) =
      adj (UniversalEnvelopingAlgebra.lift ℂ (δ₁) (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    change adj (extendNormOneLieAction D C s (δ₁) (inc X)) = adj ((δ₁) X)
    apply congrArg adj
    have hfactor : (φ (inc X)).factor = 0 := by
      change ((φ) ((φ).symm (harrisUnitaryLieInclusion n I X))).factor = 0
      rw [LieEquiv.apply_symm_apply]
      rfl
    change (δ₁) (normOneLieProjection D C (inc X)) + ((φ (inc X)).factor / 2 * s) • 1 = (δ₁) X
    simp only [normOneLieProjection_inclusion, hfactor, zero_div, zero_mul, zero_smul, add_zero]
  obtain ⟨c, hc⟩ := harrisFinitePartInfinitesimalCharacter D C χ⁻¹ P hcentre
    (harrisLowerPlaceCenter D C i z).val (harrisLowerPlaceCenter D C i z).property
  refine ⟨c, ?_⟩
  have h0 : (P.lie.comp (inc)).comp (harrisMatrixPlaceLie n I i) =
      P.lie.comp (harrisLowerPlaceLie D C i) := by
    apply LieHom.ext
    intro Y
    rfl
  have h1 : UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (inc))
      (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i) z) = c • 1 := by
    rw [← AlgHom.comp_apply, ← lift_comp_lieEnvelopingMap, h0, lift_comp_lieEnvelopingMap,
      AlgHom.comp_apply]
    exact hc.trans (Algebra.algebraMap_eq_smul_one c)
  have h2 : adj (UniversalEnvelopingAlgebra.lift ℂ (δ₁)
      (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i) z)) = c • 1 := by
    exact (DFunLike.congr_fun he
      (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i) z.val)).symm.trans h1
  rw [lift_comp_lieEnvelopingMap, AlgHom.comp_apply]
  have h3 := congrArg adj.symm h2
  rw [AlgEquiv.symm_apply_apply] at h3
  rw [h3, map_smul, map_one]

end PlaceScalar

section Weights

open Langlands.Representation.GLHighestWeight

/-- The weight coordinates of `hwPoly e` at a place add up to its degree at that place. -/
theorem sum_hwWeight_eq_hwPlaceDegree {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (e : I → Fin n → ℕ) (i : I) :
    ∑ c : Fin n, (hwWeight e i c : ℤ) = hwPlaceDegree e i := by
  unfold hwPlaceDegree hwWeight
  push_cast
  calc
    _ = ∑ m : Fin n, ∑ c : Fin n, if c ≤ m then (e i m : ℤ) else 0 := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      have h : Finset.univ.filter (fun c : Fin n => c ≤ m) = Finset.Iic m := by
        ext c
        simp
      rw [← Finset.sum_filter, h]
      simp [Fin.card_Iic, mul_comm]

/-- For a decreasing integral weight, a scalar at a place acts in the determinant-twisted
model through the sum of the weight coordinates at that place. -/
theorem hwTwistPlaceDegree_weightExponents {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (wt : I → Fin (n + 1) → ℤ) (hwt : ∀ i, Antitone (wt i)) (i : I) :
    hwTwistPlaceDegree (weightExponents wt) (weightShift wt) i = ∑ p, wt i p := by
  have hdeg := sum_hwWeight_eq_hwPlaceDegree (weightExponents wt) i
  have hnonneg : 0 ≤ hwPlaceDegree (weightExponents wt) i :=
    hdeg ▸ Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hwTwistPlaceDegree, Int.toNat_of_nonneg hnonneg, ← hdeg,
    Finset.sum_congr rfl fun p _ => (hwWeight_weightExponents wt hwt i p).symm,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Weights

section CoefficientWeights

universe u v w a

open AlgebraInvolution Langlands.Archimedean.Kostant
open scoped TensorProduct

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {n : ℕ} (D : CentralSimpleUnitaryData E F B n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "Vc" => ℂ ⊗[L] W
local notation "M" => GLProd ℂ (fun _ : I => n)
local notation "ξ" => harrisCoefficientMatrixLie D C ρ

/-- At every place the coordinates of an integral highest weight of the dual coefficient
representation add up to minus those of an integral highest weight of the coefficient
representation. -/
theorem sum_harrisCoefficientDualWeight_eq_neg [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) (v : Vc) (μ : I → Fin n → ℤ)
    (hv : IsProductHighestWeightVector ξ (fun i j => (μ i j : ℂ)) v)
    (f : Module.Dual ℂ Vc) (wtD : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wtD i p : ℂ)) f) (i : I) :
    ∑ p, wtD i p = -∑ p, μ i p := by
  have hwt := hf.2.2 (placeIdentity i) (fun j p q hpq => placeIdentity_diag j p q hpq)
  rw [weight_pairing_placeIdentity, harrisCoefficientDualMatrixLie_eq_neg_dual,
    placeIdentity_acts_by_weight D C ρ hρ v μ hv] at hwt
  have he (x : Vc) : (-((∑ p, μ i p : ℤ) : ℂ)) * f x = ((∑ p, wtD i p : ℤ) : ℂ) * f x := by
    simpa only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, smul_eq_mul, neg_mul] using
      congrArg (fun ℓ : Module.Dual ℂ Vc => ℓ x) hwt
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf.1 (LinearMap.ext h)
  have heq : -(∑ p, μ i p) = ∑ p, wtD i p := by
    exact_mod_cast mul_right_cancel₀ hx (he x)
  exact heq.symm

end CoefficientWeights

section Tensor

universe u v w a

open AlgebraInvolution Langlands.Archimedean.Kostant Langlands.Representation.GLHighestWeight
open scoped TensorProduct

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {m : ℕ} (D : CentralSimpleUnitaryData E F B (m + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (m + 2) Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)
  (wtB : Fin (m + 2) → ℤ) (hwtB : Antitone wtB)
  (ew : {j : J // j ≠ eI C.distinguished} → Fin (m + 2) → ℕ)
  (cw : {j : J // j ≠ eI C.distinguished} → ℤ)

local notation "I" => E →+* ℝ
local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)
local notation "I₀" => {j : J // j ≠ eI C.distinguished}
local notation "Vc" => ℂ ⊗[L] W
local notation "Mat" => Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ
local notation "T" => harrisCompactTensorDiscreteSeries wtB hwtB (d := eI C.distinguished) ew cw
local notation "δT" => harrisCompactTensorLie wtB hwtB (d := eI C.distinguished) ew cw
local notation "d" => C.distinguished

/-- The coefficient's dual and the tensor representation have a common infinitesimal
character, once each matrix place of `U(𝔤𝔩_n(ℂ))`'s centre acts on the tensor
representation by scalars. -/
theorem hasCommonInfinitesimalCharacter_harrisCompactTensor
    (hρ : IsIrreducibleCoefficient D ρ)
    (x : Vc) (μ : I → Fin (m + 2) → ℤ)
    (hx : IsProductHighestWeightVector (harrisCoefficientMatrixLie D C ρ)
      (fun i p => (μ i p : ℂ)) x)
    (f : Module.Dual ℂ Vc) (wtD : I → Fin (m + 2) → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wtD i p : ℂ)) f)
    (hwB : wtB = fun j => -μ d j.rev)
    (hcw : ∀ (j : I₀) (p : Fin (m + 2)), (hwWeight ew j p : ℤ) + cw j = wtD (eI.symm j.val) p)
    (hs : ∀ (i : I) (z : VermaGL.center (m + 2)), ∃ s : ℂ, UniversalEnvelopingAlgebra.lift ℂ
      (((δT).comp (harrisUnitaryLiePlaceReindex eI).toLieHom).comp
        (harrisMatrixPlaceLie (m + 2) I i)) z = s • 1) :
    HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp (normOneLieInclusion D C))
      ((δT).comp (harrisUnitaryLiePlaceReindex eI).toLieHom) := by
  refine (hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace (m + 2) I
    ((coefficientDualLie D ρ).comp (normOneLieInclusion D C))
    ((δT).comp (harrisUnitaryLiePlaceReindex eI).toLieHom)).2 ?_
  intro i z
  have hsz := hs i z
  obtain ⟨s, hs⟩ := hsz
  have hre : ((δT).comp (harrisUnitaryLiePlaceReindex eI).toLieHom).comp
        (harrisMatrixPlaceLie (m + 2) I i) =
      (δT).comp (harrisMatrixPlaceLie (m + 2) (J) (eI i)) := by
    apply LieHom.ext
    intro Y
    exact congrArg (⇑(δT)) (harrisUnitaryLiePlaceReindex_harrisMatrixPlaceLie eI i Y)
  have hs' : UniversalEnvelopingAlgebra.lift ℂ
      ((δT).comp (harrisMatrixPlaceLie (m + 2) J (eI i))) z = s • 1 :=
    (congrArg (fun φ => UniversalEnvelopingAlgebra.lift ℂ φ z.val) hre).symm.trans hs
  refine ⟨s, ?_, hs⟩
  by_cases hi : i = d
  · subst hi
    have h1 := harrisCompactTensorLie_place_distinguished wtB hwtB ew cw z hs'
    have hc := lift_harrisCoefficientDualPlaceLie_eq_rightCharacter D C ρ hρ x μ hx d z
    rw [harrisCoefficientDualPlaceLie_eq_comp] at hc
    rw [hwB, character_harrisBallRightWeight (μ d)] at h1
    rw [hc, h1]
  · have hj : eI i ≠ eI d := eI.injective.ne hi
    have h1 := harrisCompactTensorLie_place_character wtB hwtB ew cw ⟨eI i, hj⟩ z hs'
    have hc := lift_harrisCoefficientDualPlaceLie_eq_character D C ρ hρ f wtD hf i z
    rw [harrisCoefficientDualPlaceLie_eq_comp] at hc
    have hw : (fun p : Fin (m + 2) =>
        (((hwWeight ew ⟨eI i, hj⟩ p.rev : ℤ) + cw ⟨eI i, hj⟩ : ℤ) : ℂ)) =
        fun p => (wtD i p.rev : ℂ) := by
      funext p
      rw [hcw]
      simp
    rw [hw] at h1
    rw [hc, h1]

omit [FiniteDimensional L W] in
/-- On the norm-one centre, the tensor representation transported by the reindexed chart
has the inverse of the coefficient's central character, provided its placewise scalar
exponents are the sums of the dual highest weight's coordinates. -/
theorem harrisCompactTensor_centralCharacter (hr : 3 ≤ m + 2 ∨ ∃ i, i ≠ d)
    (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ Vc) (wtD : I → Fin (m + 2) → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wtD i p : ℂ)) f)
    (hJ : ∀ j : I₀, hwTwistPlaceDegree ew cw j = ∑ p, wtD (eI.symm j.val) p)
    (hB : ∑ j, wtB j = ∑ p, wtD d p)
    (z : Subgroup.center G) (hz : z.val ∈ normOne σ₀)
    (x : HarrisCompactTensorSpace wtB hwtB ew) :
    T (harrisReindexedNormOneChart D C eI hpos ⟨z.val, hz⟩) x = (χ⁻¹ z : ℂ) • x := by
  have hn : 0 < m + 2 := by omega
  have key := (harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower D C ρ hr hn χ hχ
    f wtD hf ((T).comp (harrisReindexedNormOneChart D C eI hpos).toMulEquiv.toMonoidHom)).2 ?_
  · exact key z hz x
  intro t y
  let p := (harrisNormOneMatrixChart D C hr).symm (harrisSignatureCircleScalar (m + 2) d t)
  have hp : harrisNormOneChart D C hpos p = harrisSignatureCircleScalar (m + 2) d t := by
    have h1 : harrisNormOneChart D C hpos p = harrisNormOneMatrixChart D C hr p := by
      apply (harrisArchimedeanInvolution (m + 2) I d).unitaryInclusion_injective
      rw [harrisNormOneChart_apply]
      exact (harrisNormOneGroupChart_inclusion D C hr p).symm
    rw [h1]
    exact (harrisNormOneMatrixChart D C hr).apply_symm_apply _
  let t' : J → ℂˣ := fun j => Circle.toUnits (t (eI.symm j))
  have ht : ∀ j, (harrisReindexedNormOneChart D C eI hpos p).val.val j = (t' j : ℂ) • 1 := by
    intro j
    change (harrisNormOneChart D C hpos p).val.val (eI.symm j) = _
    rw [hp, harrisSignatureCircleScalar_matrix]
    rfl
  change T (harrisReindexedNormOneChart D C eI hpos p) y = _
  rw [harrisCompactTensorDiscreteSeries_scalar wtB hwtB ew cw _ t' ht y]
  congr 1
  simp only [harrisScalarPowerCharacter_apply, Units.val_mul, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, t', Circle.toUnits_apply, Units.val_mk0, hJ, hB,
    Equiv.symm_apply_apply]
  rw [← Equiv.prod_comp eI.symm (fun i => (t i : ℂ) ^ ∑ p, wtD i p),
    Fintype.prod_eq_mul_prod_subtype_ne _ (eI d)]
  simp only [Equiv.symm_apply_apply]
  rw [mul_comm]

end Tensor

section PositiveCase

universe u v w a

open AlgebraInvolution Langlands.Archimedean.Kostant Langlands.Representation.GLHighestWeight
open scoped TensorProduct

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {m : ℕ} (D : CentralSimpleUnitaryData E F B (m + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (m + 2) Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)

local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)

include eI in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- In the positive-multiplier case, the transported tensor product of the ball discrete
series at the distinguished place with the unitarized determinant-twisted models at the
compact places is a packet member on a carrier in the lowest universe. -/
theorem exists_isPacketMember_of_equiv (hr : 3 ≤ m + 2 ∨ ∃ i, i ≠ C.distinguished)
    (hρ : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] :
    ∃ P : RealRepresentation.{u,v,w,0} D C, IsPacketMember D C ρ μ χ P := by
  have hn : 0 < m + 2 := by omega
  have hpos : ∀ g : G₁, 0 < (multiplier σ₀ g.val : ℝ) :=
    fun g => harrisMultiplier_pos D C hn hr g.val
  obtain ⟨x, μw, hx, hμw⟩ := exists_harrisCoefficientIntegralHighestWeight D C ρ hρ
  obtain ⟨f, wtD, hf, hwtD, -⟩ := exists_harrisCoefficientDualIntegralHighestWeight D C ρ hρ
  let wtB : Fin (m + 2) → ℤ := fun j => -μw C.distinguished j.rev
  have hwtB : Antitone wtB := fun a b hab => neg_le_neg (hμw _ (Fin.rev_le_rev.mpr hab))
  let wtJ : {j : J // j ≠ eI C.distinguished} → Fin (m + 2) → ℤ :=
    fun j => wtD (eI.symm j.val)
  have hwtJ : ∀ j, Antitone (wtJ j) := fun j => hwtD _
  let ew := weightExponents wtJ
  let cw := weightShift wtJ
  let : MeasurableSpace (HarrisUnitaryGroup (m + 2) J (eI C.distinguished)) := borel _
  have : BorelSpace (HarrisUnitaryGroup (m + 2) J (eI C.distinguished)) := ⟨rfl⟩
  let : SecondCountableTopology (J → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (J → Fin (m + 2) → Fin (m + 2) → ℂ))
  let : SecondCountableTopology (J → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (J → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology (HarrisUnitaryGroup (m + 2) J (eI C.distinguished)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : MeasurableMul₂ (HarrisUnitaryGroup (m + 2) J (eI C.distinguished)) :=
    ⟨continuous_mul.measurable⟩
  have : MeasurableInv (HarrisUnitaryGroup (m + 2) J (eI C.distinguished)) :=
    ⟨continuous_inv.measurable⟩
  have : CompleteSpace (HarrisBallDiscreteSeriesSpace wtB hwtB) :=
    IsComplete.completeSpace_coe ((Submodule.isClosed_topologicalClosure _).isComplete)
  have hB : ∑ j, wtB j = ∑ p, wtD C.distinguished p := by
    rw [sum_harrisCoefficientDualWeight_eq_neg D C ρ hρ x μw hx f wtD hf,
      ← Finset.sum_neg_distrib]
    exact Equiv.sum_comp Fin.revPerm (fun j => -μw C.distinguished j)
  have hcen := harrisCompactTensor_centralCharacter D C ρ eI wtB hwtB ew cw hr hpos χ hχ f wtD hf
    (fun j => hwTwistPlaceDegree_weightExponents wtJ hwtJ j) hB
  have hπ := isContinuousRepresentation_harrisCompactTensorDiscreteSeries wtB hwtB
    (d := eI C.distinguished) ew cw
  have hirrπ := isTopologicallyIrreducible_harrisCompactTensorDiscreteSeries wtB hwtB
    (d := eI C.distinguished) ew cw
  have hadm := isAdmissible_harrisCompactTensorDiscreteSeries wtB hwtB
    (d := eI C.distinguished) ew cw
  have hGK := isGKModule_harrisCompactTensorDiscreteSeries wtB hwtB
    (d := eI C.distinguished) ew cw
  have hs := fun i z => exists_lift_harrisNormOnePlace_eq_smul D C ρ eI hpos χ
    (harrisCompactTensorDiscreteSeries wtB hwtB (d := eI C.distinguished) ew cw)
    (harrisCompactTensorLie wtB hwtB (d := eI C.distinguished) ew cw) hρ hχ hπ hirrπ hadm hGK
    (fun hγ v => hasDerivAt_harrisCompactTensorDiscreteSeries wtB hwtB ew cw hγ v) hcen i z
  have hinf := hasCommonInfinitesimalCharacter_harrisCompactTensor D C ρ eI wtB hwtB ew cw hρ
    x μw hx f wtD hf rfl (fun j p => hwWeight_weightExponents wtJ hwtJ j p) hs
  obtain ⟨P, hP⟩ := harrisNormOnePacketRepresentation D C ρ eI hpos χ
    (harrisCompactTensorDiscreteSeries wtB hwtB (d := eI C.distinguished) ew cw)
    (harrisCompactTensorLie wtB hwtB (d := eI C.distinguished) ew cw) hρ hχ hπ hirrπ hadm hGK
    (fun hγ v => hasDerivAt_harrisCompactTensorDiscreteSeries wtB hwtB ew cw hγ v)
    (inner_harrisCompactTensorDiscreteSeries wtB hwtB ew cw)
    (fun ν _ _ _ y y' => memLp_harrisCompactTensorDiscreteSeries_coeff wtB hwtB ew cw ν y y')
    hcen hinf μ
  exact ⟨P, hP⟩

end PositiveCase

section PositiveRank

universe u v w a h

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {n : ℕ} (D : CentralSimpleUnitaryData E F B n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)

/-- When the rank is at least three or some real place other than the distinguished one
exists, the Harris packet has a member in every carrier universe. -/
theorem exists_isPacketMember_of_rank (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hρ : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] :
    ∃ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := C.rank_gt_one; omega⟩
  obtain ⟨P, hP⟩ := exists_isPacketMember_of_equiv D C ρ (Fintype.equivFin (E →+* ℝ)) hr hρ χ hχ μ
  exact RealRepresentation.exists_isPacketMember_ulift (P₀ := P) (hP := hP)

/-- `HarrisDiscreteSeriesExistenceStatement` in the case of rank two with a single real
place, the only case in which the norm-one group contains elements of multiplier `-1`. -/
def HarrisSinglePlaceDiscreteSeriesExistenceStatement : Prop :=
  n = 2 → (∀ i : E →+* ℝ, i = C.distinguished) →
    HarrisDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ

/-- `HarrisDiscreteSeriesExistenceStatement` follows from its case of rank two with a single
real place. -/
theorem harrisDiscreteSeriesExistence_of_singlePlace
    (hsingle : HarrisSinglePlaceDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ) :
    HarrisDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ := by
  by_cases hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished
  · intro hρ χ hχ μ hμ
    exact exists_isPacketMember_of_rank D C ρ hr hρ χ hχ μ
  · have h3 : ¬ 3 ≤ n := fun h3 => hr (Or.inl h3)
    have h1 := C.rank_gt_one
    refine hsingle (by omega) fun i => ?_
    by_contra hi
    exact hr (Or.inr ⟨i, hi⟩)

end PositiveRank

end Langlands.Shimura.KottwitzReal
