import Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelStatement
import Langlands.Shimura.PEL.HarrisTaylorCMUnitarySmoothComparison
import Langlands.Shimura.Unitary.SimilitudeCentralTensorTriviality

/-! # The fixed-character comparison for the archimedean pair at small level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 80000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] cmHarrisCochainFintypeEmb cmHarrisCochainCharacterFormsAddCommGroup
  cmHarrisCochainFormsAddCommGroup

private theorem bijective_of_equiv_square {A B A' B' : Type*}
    (e : A ≃ A') (e' : B ≃ B') (f : A → B) (g : A' → B')
    (h : ∀ x, e' (f x) = g (e x)) (hg : Function.Bijective g) :
    Function.Bijective f := by
  constructor
  · intro x y he
    exact e.injective (hg.injective ((h x).symm.trans ((congrArg e' he).trans (h y))))
  · intro y
    obtain ⟨a, ha⟩ := hg.surjective (e' y)
    refine ⟨e.symm a, e'.injective ?_⟩
    rw [h, e.apply_symm_apply, ha]

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "P" => D.archimedeanPair C
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) (E →+* ℝ) C.distinguished
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "ρW" => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "πW" => D.coefficientCharacterLieAction C z χ⁻¹ had ρ
local notation "Smooth(" H ")" => CMHarrisSmoothLevel D C χ H
local notation "ρS(" H ")" => cmHarrisSmoothLevelKAction D C χ H
local notation "πS(" H ")" => cmHarrisSmoothLevelLieAction D C χ H
local notation "ρA(" H ")" => D.automorphicCharacterLevelKAction C z χ hz H
local notation "πA(" H ")" => D.automorphicCharacterLevelLieAction C z χ had H
local notation "T" => tensorRightCoefficientIntertwiners ρW πW
local notation "TQ" => tensorRightCoefficientIntertwiners
  ((ρW).comp (ιQ).groupHom) ((πW).comp (ιQ).lieHom)

private local instance : AddCommGroup (D.rationalCharacterFunctions C z χ) := Submodule.addCommGroup _
private local instance (H : Subgroup Gf) : AddCommGroup (Smooth(H)) := Submodule.addCommGroup _

omit [IsCMField F] [Module.Finite ℚ A] [Module.Finite K W] in
private theorem smoothLevelTensor_positiveRealScalar (H : Subgroup Gf) (s : positiveRealScalars) :
    ((ρS(H)).tprod ρW) (z s) = 1 := by
  apply TensorProduct.ext'
  intro f w
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
  have hf : ρS(H) (z s) f = (χ s : ℂ) • f := Subtype.ext (Subtype.ext (f.val.property s))
  have hw : ρW (z s) w = ((χ s : ℂ)⁻¹) • w := by
    apply Subtype.ext
    have h := w.property s
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at h
    rw [Submodule.coe_smul]
    exact h
  rw [hf, hw, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    mul_inv_cancel₀ (Units.ne_zero (χ s)), one_smul]

private theorem hasDerivAt_smoothLevelScalar {H : Subgroup Gf}
    (f : Smooth(H)) (p : D.AdelicPoints) :
    HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ) * f.val.val.val p)
      ((πS(H) Z f).val.val.val p) 0 := by
  let g := D.rationalToSmooth f.val.val
  let X := D.positiveRealScalarLieGenerator
  have hd :
      HasDerivAt (fun t : ℝ => g.val (p.1 * D.pointsExp C (t • X), p.2))
        ((D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X) g).val p) 0 := by
    obtain ⟨Ω, F₀, hΩ, hp, hF₀, hloc⟩ := D.smoothFunctions_isSmoothIn g p.2 p.1
    have h := CentralSimpleUnitaryData.hasDerivAt_of_localModel (C := C) hΩ hF₀ hloc X hp
    rw [D.smoothLie_tmul, one_smul, D.smoothDerivative_apply_coe,
      D.rightDerivative_eq_of_localModel hΩ hF₀ hloc X hp]
    exact h
  change HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ) * f.val.val.val p)
    ((D.smoothLie C Z g).val p) 0
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change (χ (positiveRealScalarExp t) : ℂ) * f.val.val.val p =
    f.val.val.val (p.1 * D.pointsExp C (t • D.positiveRealScalarLieGenerator), p.2)
  rw [D.pointsExp_positiveRealScalarLieGenerator C, cmHarrisSmoothLevel_scalar D C χ f]

omit [IsCMField F] in
private theorem coefficientScalarDerivative {c : ℂ}
    (hc : HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) c 0) (w : Wχ) :
    πW Z w = (-c) • w := by
  apply Subtype.ext
  change D.coefficientLie ρ Z w.val = (-c) • w.val
  have hz' : D.coefficientLie ρ Z w.val + c • w.val = 0 := by
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
    have hd := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ
      D.positiveRealScalarLieGenerator ℓ w.val
    have hcurve (t : ℝ) :
        (χ (positiveRealScalarExp t) : ℂ) *
          ℓ (D.coefficientRepresentation ρ (D.pointsExp C (t • D.positiveRealScalarLieGenerator))
            w.val) = ℓ w.val := by
      have h := w.property (positiveRealScalarExp t)
      change D.coefficientRepresentation ρ
          (scalarPoint D.rationalInvolution (positiveRealScalarExp t).val) w.val =
        ((χ⁻¹) (positiveRealScalarExp t) : ℂ) • w.val at h
      rw [D.pointsExp_positiveRealScalarLieGenerator C, h, map_smul, smul_eq_mul,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    have hprod := hc.mul hd
    simp only [zero_smul, D.pointsExp_zero, _root_.map_one, Module.End.one_apply,
      positiveRealScalarExp_zero, Units.val_one, one_mul] at hprod
    have hsum : c * ℓ w.val + ℓ (D.coefficientLie ρ Z w.val) = 0 :=
      (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hcurve t).symm)).unique
        (hasDerivAt_const (0 : ℝ) (ℓ w.val))
    exact hℓ (by rw [map_add, map_smul, smul_eq_mul, add_comm, hsum])
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz'

private theorem smoothLevelTensor_positiveRealScalarLie (H : Subgroup Gf) :
    lieTensorRepresentation (πS(H)) πW Z = 0 := by
  apply TensorProduct.ext'
  intro f w
  simp only [lieTensorRepresentation_tmul, LinearMap.zero_apply]
  by_cases hf : f = 0
  · simp [hf]
  have hpoint : ∃ p : D.AdelicPoints, f.val.val.val p ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (Subtype.ext (Subtype.ext (funext h))))
  obtain ⟨p, hp⟩ := hpoint
  let c := (πS(H) Z f).val.val.val p * (f.val.val.val p)⁻¹
  have hc : HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) c 0 := by
    have hd := (hasDerivAt_smoothLevelScalar D C χ f p).mul_const (f.val.val.val p)⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ hp, mul_one] using hd
  have hS : πS(H) Z f = c • f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext a
    exact (hasDerivAt_smoothLevelScalar D C χ f a).unique (hc.mul_const (f.val.val.val a))
  have hW := coefficientScalarDerivative D C ρ χ hc w
  rw [hS, hW, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  exact (add_smul c (-c) (f ⊗ₜ[ℂ] w)).symm.trans (by rw [add_neg_cancel, zero_smul])

variable {U : SmallCMLevel D} (S : CMHarrisCompactComponents D C U)

local notation "H" => (inverseOpposite U.obj).subgroup

include S in
/-- The fixed-character inclusion induces a cohomology bijection for the actual
archimedean pair at a small level with a compact component atlas. -/
theorem cmHarrisArchimedeanSmoothComparison (q : ℕ) :
    Function.Bijective (cmHarrisAutomorphicSmoothCharacterMap D C ρ χ q H) := by
  let e := D.actualUnitaryRelativeCohomologyEquiv C (Nat.succ_pos r)
    ((ρA(H)).tprod ρW) (lieTensorRepresentation (πA(H)) πW)
    (D.automorphicLevelTensor_positiveRealScalar C ρ χ H)
    (D.automorphicLevelTensor_positiveRealScalarLie C ρ χ H) q
  let e' := D.actualUnitaryRelativeCohomologyEquiv C (Nat.succ_pos r)
    ((ρS(H)).tprod ρW) (lieTensorRepresentation (πS(H)) πW)
    (smoothLevelTensor_positiveRealScalar D C ρ χ H)
    (smoothLevelTensor_positiveRealScalarLie D C ρ χ H) q
  let a := T (cmHarrisFormsToSmoothLevel D C χ H)
  let f := (P).cohomologyMap a q
  let g := (Q).cohomologyMap (TQ (cmHarrisFormsToSmoothUnitaryLevel D C χ H)) q
  have hn := cohomologyPullback_natural (ιQ) a q
  have he (x) : e' (f x) = g (e x) := by
    have hx := LinearMap.congr_fun hn x
    exact hx
  have hg := cmHarrisUnitarySmoothComparison D C χ ρ S q
  have hb := bijective_of_equiv_square e.toEquiv e'.toEquiv f g he hg
  exact hb

/-- The small-level equivalence whose forward map is induced by inclusion for the
actual archimedean pair. -/
abbrev cmHarrisArchimedeanSmoothComparisonEquiv (q : ℕ) :=
  LinearEquiv.ofBijective (cmHarrisAutomorphicSmoothCharacterMap D C ρ χ q H)
    (cmHarrisArchimedeanSmoothComparison D C ρ χ S q)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
