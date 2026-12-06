import Langlands.Shimura.Coefficients.AlgebraicMultiplierTwist
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Shimura.PEL.HarrisTaylorCMUnitaryPairCohomology
import Langlands.Shimura.Unitary.ClozelArchimedeanSign
import Langlands.Shimura.Unitary.ClozelTwistedArchimedeanActions
import Langlands.Shimura.Unitary.ClozelTwistedTensorFactors

/-! # The normalized coefficient cohomology of the selected similitude summand -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry _root_.Algebra
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution KottwitzReal Langlands.Archimedean Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "J" => harrisArchimedeanInvolution (r + 1) I d₀
local notation "σ" => D.rationalInvolution
local notation "P" => D.archimedeanPair C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "incU" => D.unitaryArchimedeanPairInclusion C
local notation "rep" => cmHarrisRealCoefficientRep D C

/-- Twist the coefficient by an integral power of the multiplier. If the
original real scalar exponent is `w` and `(e : ℤ) + w` is even, the normalized
coefficient has scalar exponent `−e`. -/
def clozelNormalizedCoefficient (e : ℕ) (w : ℤ) :
    ((σ).baseChange K).AlgebraicRepresentation W :=
  ρ.twistMultiplier (clozelCoefficientMultiplierExponent e w)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
set_option maxHeartbeats 1300000 in
private theorem cmHarrisRealCoefficientRep_twistMultiplier_apply (m : ℤ)
    (g : HarrisRealGroup (r + 1) I d₀) (v : ℂ ⊗[K] W) :
    rep (ρ.twistMultiplier m) g v = ((((J).multiplier g : ℝ) : ℂ) ^ m) • rep ρ g v := by
  let a := (C.realSimilitudesEquiv D.totallyRealBasis).symm g
  have ha : ((σ).baseChange ℝ).multiplier a = (J).multiplier g := by
    have h := C.realSimilitudesEquiv_multiplier D.totallyRealBasis a
    change (J).multiplier ((C.realSimilitudesEquiv D.totallyRealBasis)
      ((C.realSimilitudesEquiv D.totallyRealBasis).symm g)) = _ at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  let p := cmHarrisRealCoefficientMap (K := K) D C g
  have hp : Points.multiplier ((σ).baseChange K) ℂ p =
      RationalIdeleSign.complexOfRealUnit ((J).multiplier g) := by
    change (((σ).baseChange K).baseChange ℂ).multiplier
      (baseChangeTowerSimilitudes K ℂ σ
        ((σ).pointsMap (Complex.ofRealAm.restrictScalars ℚ) a)) = _
    rw [baseChangeTowerSimilitudes_multiplier]
    change Points.multiplier σ ℂ ((σ).pointsMap (Complex.ofRealAm.restrictScalars ℚ) a) = _
    rw [pointsMap_multiplier]
    change Units.map (Complex.ofRealAm.restrictScalars ℚ).toMonoidHom
      (((σ).baseChange ℝ).multiplier a) = _
    rw [ha]
    rfl
  change (ρ.twistMultiplier m).act ℂ p v = _
  rw [AlgebraicRepresentation.twistMultiplier_act, hp]
  change ((RationalIdeleSign.complexOfRealUnit ((J).multiplier g) ^ m : ℂˣ) : ℂ) •
    rep ρ g v = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
set_option maxHeartbeats 850000 in
private theorem cmHarrisRealCoefficientRep_twistMultiplier_unitary (m : ℤ) :
    (rep (ρ.twistMultiplier m)).comp (J).unitaryInclusion = (rep ρ).comp (J).unitaryInclusion := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  change rep (ρ.twistMultiplier m) ((J).unitaryInclusion k) v =
    rep ρ ((J).unitaryInclusion k) v
  rw [cmHarrisRealCoefficientRep_twistMultiplier_apply D C]
  change ((1 : ℂ) ^ m) • rep ρ ((J).unitaryInclusion k) v = _
  rw [one_zpow, one_smul]

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
set_option maxHeartbeats 850000 in
private theorem cmHarrisRealCoefficientRep_normalized_scalar (e : ℕ) (w : ℤ)
    (hw : ∀ t : ℝˣ, rep ρ ((J).scalarSimilitude t) = ((t : ℝ) : ℂ) ^ w • LinearMap.id)
    (he : Even ((e : ℤ) + w)) (t : ℝˣ) (v : ℂ ⊗[K] W) :
    rep (clozelNormalizedCoefficient D ρ e w) (harrisSplitCentralScalar (r + 1) I d₀ t) v =
      ((t : ℝ) : ℂ) ^ (-(e : ℤ)) • v := by
  change rep (ρ.twistMultiplier (clozelCoefficientMultiplierExponent e w)) ((J).scalarSimilitude t) v = _
  rw [cmHarrisRealCoefficientRep_twistMultiplier_apply D C, hw, multiplier_scalarSimilitude,
    LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  have h := congrArg (fun u : ℂˣ => (u : ℂ))
    (clozelCoefficientScalar_twist he (RationalIdeleSign.complexOfRealUnit t))
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] at h
  change ((t : ℝ) : ℂ) ^ w * (((t : ℝ) : ℂ) ^ 2) ^ clozelCoefficientMultiplierExponent e w =
    ((t : ℝ) : ℂ) ^ (-(e : ℤ)) at h
  rw [Units.val_pow_eq_pow_val, Complex.ofReal_pow, mul_comm, h]

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU)}
  (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀)

local notation "S" => Q.factors
local notation "e₀" => Q.exponent
local notation "St" => Q.factors.multiplierTwist Q.exponent
local notation "ρtw" => Langlands.twist (D.clozelCompactMultiplierCharacter C e₀).toMonoidHom
  (S).compactAction
local notation "πtw" => D.clozelMultiplierLieTwist C (S).lieAction e₀
local notation "ρt" w => clozelNormalizedCoefficient D ρ Q.exponent w

private theorem tensor_add_scalar_cancel
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (v₁ : V₁) (v₂ : V₂) (a : ℂ) :
    (a • v₁) ⊗ₜ[ℂ] v₂ + v₁ ⊗ₜ[ℂ] ((-a) • v₂) = 0 := by
  rw [← TensorProduct.smul_tmul' a v₁ v₂, TensorProduct.tmul_smul (-a) v₁ v₂,
    ← add_smul, add_neg_cancel, zero_smul]

omit [IsCMField F] in
set_option maxHeartbeats 5000000 in
/-- Nonzero unitary cohomology gives cohomology for the norm-twisted
similitude factor and the normalized coefficient in the same degree. -/
theorem nontrivial_tensorCohomology_clozelNormalizedCoefficient
    (hD : D.IsDivision) (w : ℤ)
    (hw : ∀ t : ℝˣ, rep ρ ((J).scalarSimilitude t) = ((t : ℝ) : ℂ) ^ w • LinearMap.id)
    {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)}
    (hξ : IsHarrisUnitaryDifferential ((rep ρ).comp (J).unitaryInclusion) ξ)
    (q : ℕ) (h : Nontrivial (harrisUnitaryTensorCohomology
      ((S).compactAction.comp (incU).groupHom) ((S).lieAction.comp (incU).lieHom)
      ((rep ρ).comp (J).unitaryInclusion) ξ q)) :
    Nontrivial ((P).tensorCohomology (St).compactAction (St).lieAction
      (D.coefficientKRepresentation C (ρt w)) (D.coefficientLie (ρt w)) q) := by
  change Nontrivial ((P).tensorCohomology ρtw πtw
    (D.coefficientKRepresentation C (ρt w)) (D.coefficientLie (ρt w)) q)
  have he := Q.even_of_tensorCohomology D C (rep ρ) ξ w hw q h
  let m := clozelCoefficientMultiplierExponent e₀ w
  have hscalar := cmHarrisRealCoefficientRep_normalized_scalar D C ρ e₀ w hw he
  obtain ⟨ξH, hξH, hweights⟩ := cmHarrisCoefficientCentralWeights D C (ρt w)
  have hξ' : IsHarrisUnitaryDifferential ((rep (ρt w)).comp (J).unitaryInclusion) ξ := by
    change IsHarrisUnitaryDifferential ((rep (ρ.twistMultiplier m)).comp (J).unitaryInclusion) ξ
    rwa [cmHarrisRealCoefficientRep_twistMultiplier_unitary D C]
  have h' : Nontrivial (harrisUnitaryTensorCohomology
      ((S).compactAction.comp (incU).groupHom) ((S).lieAction.comp (incU).lieHom)
      ((rep (ρt w)).comp (J).unitaryInclusion) ξ q) := by
    change Nontrivial (harrisUnitaryTensorCohomology
      ((S).compactAction.comp (incU).groupHom) ((S).lieAction.comp (incU).lieHom)
      ((rep (ρ.twistMultiplier m)).comp (J).unitaryInclusion) ξ q)
    rwa [cmHarrisRealCoefficientRep_twistMultiplier_unitary D C]
  obtain ⟨htrivK, htrivL⟩ := (S).positiveRealScalar_trivial hD
  have hK (a : positiveRealScalars) (v : (S).archimedean) :
      ρtw (z a) v = ((a.val : ℝ) : ℂ) ^ e₀ • v := by
    change (D.clozelCompactMultiplierCharacter C e₀ (z a) : ℂ) • (S).compactAction (z a) v = _
    rw [D.clozelCompactMultiplierCharacter_scalar C, htrivK a, Module.End.one_apply]
  have hLie (v : (S).archimedean) : πtw Z v = (e₀ : ℂ) • v := by
    rw [D.clozelMultiplierLieTwist_apply C, D.clozelMultiplierLieCharacter_scalar C, htrivL,
      LinearMap.zero_apply, zero_add]
  refine nontrivial_tensorCohomology_of_unitaryRestriction D C (ρt w) (Nat.succ_pos r)
    hξH ρtw πtw ?_ ?_ ((S).compactAction.comp (incU).groupHom)
    ((S).lieAction.comp (incU).lieHom)
    (LinearEquiv.refl ℂ (S).archimedean) ?_ ?_ hξ' q h'
  · intro t ht
    let a : positiveRealScalars := ⟨t, ht⟩
    let c : harrisKInfinity (r + 1) I d₀ :=
      ⟨harrisSplitCentralScalar (r + 1) I d₀ t, harrisSplitCentralScalar_mem (r + 1) I d₀ t⟩
    have ha : κ (z a) = c := by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        exact (D.realMatrixEquiv C).commutes (t : ℝ)
      · rfl
    apply TensorProduct.ext'
    intro v v'
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
    change ρtw ((κ).symm c) v ⊗ₜ[ℂ]
        rep (ρt w) (harrisSplitCentralScalar (r + 1) I d₀ t) v' = _
    have hka : (κ).symm c = z a := (κ).symm_apply_eq.mpr ha.symm
    have hk : ρtw ((κ).symm c) v = ((t : ℝ) : ℂ) ^ e₀ • v :=
      (congrArg (fun k : D.archimedeanCentralizer C => ρtw k v) hka).trans (hK a v)
    calc
      _ = ((((t : ℝ) : ℂ) ^ e₀) • v) ⊗ₜ[ℂ]
          ((((t : ℝ) : ℂ) ^ (-(e₀ : ℤ))) • v') :=
        congrArg₂ (TensorProduct.tmul ℂ) hk (hscalar t v')
      _ = ((((t : ℝ) : ℂ) ^ e₀) * (((t : ℝ) : ℂ) ^ (-(e₀ : ℤ)))) • (v ⊗ₜ[ℂ] v') :=
        TensorProduct.smul_tmul_smul _ _ _ _
      _ = _ := by
        rw [← zpow_natCast, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr t.ne_zero), add_neg_cancel,
          zpow_zero, one_smul]
  · apply TensorProduct.ext'
    intro v v'
    simp only [lieTensorRepresentation_tmul, LinearMap.zero_apply, LieHom.comp_apply]
    have hZ : (φ).symm (harrisSplitCentralLieGenerator (r + 1) I) = Z :=
      (φ).symm_apply_eq.mpr (D.complexLieChartEquiv_positiveRealScalarLie C).symm
    have hweight : v' ∈ harrisSplitCentralWeightSpace (rep (ρt w)) (-(e₀ : ℤ)) :=
      fun t _ => hscalar t v'
    have hL₁ : πtw ((φ).symm (harrisSplitCentralLieGenerator (r + 1) I)) v = (e₀ : ℂ) • v :=
      (congrArg (fun x : D.complexLieAlgebra => πtw x v) hZ).trans (hLie v)
    have hL₂ : ξH (harrisSplitCentralLieGenerator (r + 1) I) v' = (-(e₀ : ℂ)) • v' := by
      simpa only [Int.cast_neg, Int.cast_natCast] using hweights.2.2 _ v' hweight
    calc
      _ = ((e₀ : ℂ) • v) ⊗ₜ[ℂ] v' + v ⊗ₜ[ℂ] ((-(e₀ : ℂ)) • v') :=
        congrArg₂ (· + ·) (congrArg (fun a => a ⊗ₜ[ℂ] v') hL₁)
          (congrArg (fun b => v ⊗ₜ[ℂ] b) hL₂)
      _ = _ := tensor_add_scalar_cancel v v' _
  · intro k v
    change (S).compactAction ((incU).groupHom k) v =
      (D.clozelCompactMultiplierCharacter C e₀ ((incU).groupHom k) : ℂ) •
        (S).compactAction ((incU).groupHom k) v
    rw [D.clozelCompactMultiplierCharacter_unitary C, Units.val_one, one_smul]
  · intro X v
    exact (D.clozelMultiplierLieTwist_unitary C (S).lieAction e₀ X v).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
