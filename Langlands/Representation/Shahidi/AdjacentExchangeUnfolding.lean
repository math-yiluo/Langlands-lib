import Langlands.Representation.Shahidi.AdjacentExchangeIntegral
import Langlands.Representation.Shahidi.EqualRankZetaUnfolding
import Langlands.Representation.Whittaker.TwoBlockJacquetCovarianceProof

/-! # Unfolding the pivot integral at fixed column -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m d : ℕ)


local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Gb" => GeneralLinear (d + 1 + (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- The extra identity block does not change the character on the pivot group. -/
theorem rectangularExchangeSecondArgument_whittaker (W : WhittakerFunctions ψ n)
    (u : N) (g : G) (X : XMat) :
    W.val (rectangularExchangeSecondArgument F m d (u.val * g) X) =
      (standardCharacter ψ m u : ℂ) * W.val (rectangularExchangeSecondArgument F m d g X) := by
  let e : upperUnipotent c F.Carrier := 1
  let U : upperUnipotent (d + 1 + (m + 1)) F.Carrier :=
    ⟨blockSum (e.val, u.val), blockSum_mem_upperUnipotent e u⟩
  have he : rectangularExchangeSecondArgument F m d (u.val * g) X =
      U.val * rectangularExchangeSecondArgument F m d g X := by
    have hb : blockSum ((1 : GeneralLinear c F.Carrier), u.val * g) =
        U.val * blockSum ((1 : GeneralLinear c F.Carrier), g) := by
      change _ = blockSum ((1 : GeneralLinear c F.Carrier), u.val) * _
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
    simp only [rectangularExchangeSecondArgument, hb, mul_assoc]
  rw [he, W.property]
  have hc : (standardCharacter ψ n U : ℂ) = (standardCharacter ψ m u : ℂ) := by
    rw [standardCharacter_apply, standardCharacter_apply]
    dsimp only [U]
    rw [sum_superdiagonal_blockSum, AddChar.map_add_eq_mul]
    have he' : (standardCharacter ψ d e : ℂ) = 1 := by simp [e]
    rw [standardCharacter_apply] at he'
    rw [he', one_mul]
  rw [hc]

/-- The integrand on the pivot group after unipotent integration. -/
def rectangularExchangeQuotientFunction (W : WhittakerFunctions ψ n)
    (W' : InverseWhittakerFunctions ψ m) (s : ℂ) (X : XMat) (g : G) : ℂ :=
  W.val (rectangularExchangeSecondArgument F m d g X) * W'.val g *
    determinantWeight abv g ((c : ℂ) / 2 - s)

theorem rectangularExchangeQuotientFunction_invariant (W : WhittakerFunctions ψ n)
    (W' : InverseWhittakerFunctions ψ m) (s : ℂ) (X : XMat) (u : N) (g : G) :
    rectangularExchangeQuotientFunction F m d ψ W W' s X (u.val * g) =
      rectangularExchangeQuotientFunction F m d ψ W W' s X g := by
  rw [rectangularExchangeQuotientFunction, rectangularExchangeSecondArgument_whittaker,
    W'.property, determinantWeight_unipotent_mul, rectangularExchangeQuotientFunction]
  change ((standardCharacter ψ m u : ℂ) * _) *
      ((((standardCharacter ψ m u)⁻¹ : ℂˣ) : ℂ) * W'.val g) * _ = _
  rw [mul_mul_mul_comm (standardCharacter ψ m u : ℂ), ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- The descended integrand for a fixed rectangular column block. -/
def rectangularExchangeQuotientIntegrand (W : WhittakerFunctions ψ n)
    (W' : InverseWhittakerFunctions ψ m) (s : ℂ) (X : XMat) : Q → ℂ :=
  descend N (rectangularExchangeQuotientFunction F m d ψ W W' s X)
    (rectangularExchangeQuotientFunction_invariant F m d ψ W W' s X)

section Pivot

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂)
  [MeasurableSpace (GeneralLinear (m + 1) F.Carrier)] [BorelSpace (GeneralLinear (m + 1) F.Carrier)]
  [MeasurableSpace (upperUnipotent (m + 1) F.Carrier)] [BorelSpace (upperUnipotent (m + 1) F.Carrier)]
  [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)] [BorelSpace (LeftUnipotentQuotient m F.Carrier)]

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3200 in
/-- Unfolding the pivot at a fixed column block gives the quotient integral
for the larger Whittaker function and the conjugate of the smaller one. -/
theorem rectangularExchangeMellin_eq_quotient
    (η : Measure G) [IsFiniteMeasureOnCompacts η]
    (dn : Measure N) [SFinite dn] [dn.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dn]
    (ν : Measure Q) (hν : IsCompatible N η dn ν)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂) (b : InvariantPositiveForm π₁)
    (hb : IsWhittakerPairingNormalized ψ m π₁ b ℓ₁ dn)
    (s : ℂ) (v₁ t : V₁) (v₂ : V₂) (h₁ : ℓ₁.val v₁ ≠ 0)
    (W' : InverseWhittakerFunctions ψ m) (hw : ∀ g, W'.val g = starRingEnd ℂ (ℓ₁.val (π₁ g t)))
    (X : XMat) :
    let f (g : G) := rectangularExchangeMellinKernel F m d π₁ π₂ (b.rightFunctional t)
      ℓ₂.val v₁ v₂ s g X
    let Z := rectangularExchangeQuotientIntegrand F m d ψ (coefficientMap π₂ ℓ₂ v₂) W' s X
    Integrable f η → Integrable Z ν ∧ (∫ g, f g ∂η) = ℓ₁.val v₁ * ∫ q, Z q ∂ν := by
  intro f Z hi
  let := (T).generalLinearLocallyCompactSpace r
  let := (T).generalLinearSecondCountableTopology r
  let := (T).fieldT2
  have hN : IsClosed (N : Set G) := UpperUnipotent.isClosed
  obtain ⟨hzi, hz⟩ := hν.integral_quotientAverage_of_integrable hN hi
  let W := coefficientMap π₂ ℓ₂ v₂
  have he : quotientAverage N dn f = fun q => ℓ₁.val v₁ * Z q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change (∫ u : N, f (u.val * g) ∂dn) = ℓ₁.val v₁ *
        rectangularExchangeQuotientFunction F m d ψ W W' s X g
      let a := W.val (rectangularExchangeSecondArgument F m d g X) *
        determinantWeight abv g ((c : ℂ) / 2 - s)
      have hpt (u : N) : f (u.val * g) =
          a * whittakerPairingIntegrand ψ m π₁ b v₁ (π₁ g t) u := by
        have hdet (x : G) : ((T).determinantComplexPower r ((c : ℂ) / 2 - s) x : ℂ) =
            determinantWeight abv x ((c : ℂ) / 2 - s) := by
          rw [PadicField.TopologicalData.determinantComplexPower_apply]
          rfl
        have hinner (x : G) : b.rightFunctional t (π₁ x⁻¹ v₁) = b.inner (π₁ x t) v₁ :=
          DFunLike.congr_fun (b.dual_rightFunctional x t) v₁
        have hW (x : Gb) : ℓ₂.val (π₂ x v₂) = W.val x := rfl
        dsimp only [f, rectangularExchangeMellinKernel]
        rw [hdet, determinantWeight_unipotent_mul, hinner, hW,
          rectangularExchangeSecondArgument_whittaker, map_mul, Module.End.mul_apply]
        unfold a whittakerPairingIntegrand
        ring
      simp_rw [hpt]
      rw [integral_const_mul, hb.integral_eq, rectangularExchangeQuotientFunction, hw]
      unfold a
      ring
  rw [he] at hzi hz
  refine ⟨?_, ?_⟩
  · convert hzi.const_mul (ℓ₁.val v₁)⁻¹ using 1
    funext q
    simp only [← mul_assoc, inv_mul_cancel₀ h₁, one_mul]
  · rw [hz, integral_const_mul]

end Pivot

private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
private local instance glBorel : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (1 + (m + 1)) F.Carrier) V₂)
  [MeasurableSpace (upperUnipotent (m + 1) F.Carrier)] [BorelSpace (upperUnipotent (m + 1) F.Carrier)]
  [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)] [BorelSpace (LeftUnipotentQuotient m F.Carrier)]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
/-- The unfolded column integral uses a coefficient of the smaller smooth dual.
The pivot convergence holds for every column and every spectral parameter. -/
theorem adjacentExchangeColumnIntegral_eq_quotient
    (μ : AdditiveHaarMeasure F.Carrier)
    (dn : Measure N) [SFinite dn] [dn.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dn]
    (ν : Measure Q) (hν : IsCompatible N (rectangularExchangePivotHaar F m μ) dn ν)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ (1 + m) π₂) (b : InvariantPositiveForm π₁)
    (hb : IsWhittakerPairingNormalized ψ m π₁ b ℓ₁ dn)
    (hπ₁ : IsAdmissible π₁) (hπ₂ : IsSmooth π₂)
    (hc : ∀ K : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ K)
    (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (s : ℂ) (v₁ t : V₁) (v₂ : V₂) (h₁ : ℓ₁.val v₁ ≠ 0)
    (hW : HasWhittakerCompactScalarCover F (1 + m) (fun g => ℓ₂.val (π₂ g v₂)))
    (P : OpenAddSubgroup (Matrix (Fin (m + 1)) (Fin 1) F.Carrier)) :
    let W := coefficientMap π₂ ℓ₂ v₂
    let W' := coefficientMap (smoothContragredient π₁)
      (hermitianDualWhittakerFunctional F m π₁ ψ ℓ₁ b hπ₁ hc) (b.toSmoothDual hπ₁.1 t)
    let Z := rectangularExchangeQuotientIntegrand F m 0 ψ W W' s
    (∀ X, Integrable (Z X) ν) ∧
      adjacentExchangeColumnIntegral F m π₁ π₂ s ψ μ (b.toSmoothDual hπ₁.1 t).val ℓ₂.val v₁ v₂ P =
        ℓ₁.val v₁ * ∫ X in (P : Set _), ψ.complex (-(X (Fin.last m) 0)) *
          (∫ q, Z X q ∂ν) ∂(rectangularMeasure μ r 1) := by
  intro W W' Z
  let : IsFiniteMeasureOnCompacts (rectangularExchangePivotHaar F m μ) := by
    rw [rectangularExchangePivotHaar_eq_smul]
    infer_instance
  have hw (g : G) : W'.val g = starRingEnd ℂ (ℓ₁.val (π₁ g t)) := by
    change (hermitianDualWhittakerFunctional F m π₁ ψ ℓ₁ b hπ₁ hc).val
      (smoothContragredient π₁ g (b.toSmoothDual hπ₁.1 t)) = _
    rw [← b.toSmoothDual_apply_action, hermitianDualWhittakerFunctional_apply]
  have he (X : Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
    rectangularExchangeMellin_eq_quotient F m 0 ψ π₁ π₂ _ dn ν hν ℓ₁ ℓ₂ b hb s v₁ t v₂ h₁ W' hw X
      (rectangularExchange_integrableMellinKernel F m 0 π₁ π₂ hπ₁.1 hπ₂ hcusp hirr
        (b.toSmoothDual hπ₁.1 t) ℓ₂.val v₁ v₂ hW μ s X)
  refine ⟨fun X => (he X).1, ?_⟩
  rw [adjacentExchangeColumnIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [mul_left_comm]
  exact congrArg (ψ.complex (-(X (Fin.last m) 0)) * ·) (he X).2

end Langlands.Shahidi
