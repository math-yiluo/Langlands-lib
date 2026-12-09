import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorContinuation

/-! # Power-coroot covariance along the transverse parameter line -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter NumberField KTheory Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "M" => kpPowerCenterPreimage D₀ c
local notation "L" => kpAdelicCorootLift D₀
local notation "absIdele" => fun a : Ideles K => (((IdeleAbsoluteValue.full K a : ℝ≥0) : ℝ) : ℂ)

omit [NumberField K] [NeZero n] in
private theorem coeff_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem powerCoroot_halfModulus {i j : Fin r} (hne : i ≠ j)
    (hij : j.val = i.val + 1) (b : Ideles K) :
    let m := kpAdelicPowerCoroot D₀ c hne b
    (borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D₀ c m.2⟩ : ℂ) =
      absIdele (b ^ n) := by
  intro m
  have hp : p (m : E) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (kpAdelicCorootCoordinates i j (b ^ n)) :=
    kpAdelicCorootLift_projects D₀ hne (b ^ n)
  rw [borelHalfModulus_of_map_eq_diagonal _ hp]
  let t := (((IdeleAbsoluteValue.full K (b ^ n) : ℝ≥0) : ℝ))
  have hpos : 0 < t := IdeleAbsoluteValue.full_pos K (b ^ n)
  have hprod :
      (∏ k : Fin r, ((IdeleAbsoluteValue.full K (kpAdelicCorootCoordinates i j (b ^ n) k) :
        ℝ≥0) : ℝ) ^ borelRho r k) = t ^ borelRho r i * t⁻¹ ^ borelRho r j := by
    classical
    calc
      _ = ∏ k : Fin r, ((if k = i then t ^ borelRho r i else 1) *
          (if k = j then t⁻¹ ^ borelRho r j else 1)) := by
        apply Finset.prod_congr rfl
        intro k _
        obtain rfl | hi := eq_or_ne k i
        · simp only [kpAdelicCorootCoordinates, eq_self, ite_true, ite_eq_right hne, mul_one, t]
        obtain rfl | hj := eq_or_ne k j
        · simp only [kpAdelicCorootCoordinates, ite_eq_right hne.symm, eq_self, ite_true, map_inv,
            Units.val_inv_eq_inv_val, NNReal.coe_inv, one_mul, t]
        simp only [kpAdelicCorootCoordinates, ite_eq_right hi, ite_eq_right hj, map_one, Units.val_one,
          NNReal.coe_one, Real.one_rpow, mul_one]
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hprod, Real.inv_rpow hpos.le, ← div_eq_mul_inv, ← Real.rpow_sub hpos,
    borelRho_sub_of_succ r hij, Real.rpow_one]

/-- The factor extracted from a coroot along the line of scaled gap `z`. -/
def kpSimpleCorootWeight (z : ℂ) : Ideles K →* ℂˣ :=
  (HeckeCharacter.normPower K (1 + z / (n : ℂ))).onIdeles

omit [NeZero n] in
@[simp] theorem kpSimpleCorootWeight_apply (z : ℂ) (a : Ideles K) :
    (kpSimpleCorootWeight (n := n) z a : ℂ) = absIdele a ^ (1 + z / (n : ℂ)) :=
  HeckeCharacter.normPower_onIdeles _ _

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v : Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →*
    (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) = AdelicGL.rational K r γ)

/-- With trivial simple-root Hecke character at the base, the norm-weighted
coroot coefficient on the transverse flat family is invariant under idelic
`n`th powers. This holds for every complex parameter on the line. -/
def KPSimpleCorootPowerCovarianceStatement : Prop :=
  (∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ (ω : M →* ℂˣ) {i j : Fin r} (hne : i ≠ j), j.val = i.val + 1 →
    IsKPRootPowerHeckeCharacter D₀ c ω i j 1 →
  ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ coeff_pow hσ ω,
  ∀ (a b : _root_.IdeleGroup K) (z : ℂ) (g : E),
    let F := flatBorelFamily p f (kpSimpleDivisorParameter n z)
    let W := kpSimpleCorootWeight (K := K) (n := n) z
    ((W (e (b ^ n * a)))⁻¹ : ℂˣ) * F (L hne (e (b ^ n * a)) * g) =
      ((W (e a))⁻¹ : ℂˣ) * F (L hne (e a) * g)

theorem kpSimpleCorootPowerCovariance :
    KPSimpleCorootPowerCovarianceStatement hζ c hc ρ hJ s hs hOpen hπ σ hσ := by
  intro hcoeff ω i j hne hij hχ f hf a b z g
  let ν := kpSimpleDivisorParameter n z (r := r)
  let F := flatBorelFamily p f ν
  let W := kpSimpleCorootWeight (K := K) (n := n) z
  let m := kpAdelicPowerCoroot D₀ c hne (e b)
  have hωm : ω m = 1 := by
    have h := hχ.onIdeles_eq D₀ c coeff_pow (e b)
    rw [kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff hne (e b)] at h
    exact h.symm
  have hgap : (n : ℂ) * (ν i - ν j) = z := kpSimpleDivisorParameter_gap hij z
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hpw : W (e (b ^ n)) = HeckeCharacter.normPower K z (ideleClassMap K (e b)) *
      (HeckeCharacter.normPower K 1).onIdeles (e (b ^ n)) := by
    apply Units.ext
    rw [map_pow e, map_pow W, Units.val_pow_eq_pow_val, kpSimpleCorootWeight_apply,
      ← Complex.cpow_mul_nat, Units.val_mul]
    change absIdele (e b) ^ ((1 + z / (n : ℂ)) * (n : ℂ)) =
      ((HeckeCharacter.normPower K z).onIdeles (e b) : ℂ) *
        ((HeckeCharacter.normPower K 1).onIdeles ((e b) ^ n) : ℂ)
    rw [show (1 + z / (n : ℂ)) * (n : ℂ) = z + (1 : ℂ) * (n : ℂ) by
        rw [add_mul, div_mul_cancel₀ _ hn, add_comm],
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (IdeleAbsoluteValue.full_pos K (e b)).ne'),
      Complex.cpow_mul_nat, ← HeckeCharacter.normPower_onIdeles, ← HeckeCharacter.normPower_onIdeles,
      ← Units.val_pow_eq_pow_val, ← map_pow]
  have hF (y : E) : F ((m : E) * y) = (W (e (b ^ n)) : ℂ) * F y := by
    have h := kpFlatBorelFamily_covariance D₀ c σ hOpen hπ coeff_pow hσ hf ν m y
    dsimp only at h
    rw [kpEisensteinTwist_powerCoroot, hωm, one_mul, hgap,
      powerCoroot_halfModulus hζ c hc ρ hJ s hs hne hij (e b)] at h
    rw [hpw, Units.val_mul, HeckeCharacter.normPower_onIdeles, Complex.cpow_one, map_pow e]
    simpa only [F, mul_assoc] using h
  have hmul := kpAdelicCorootLift_mul hζ c hc ρ hJ s hs hcoeff hne (b ^ n) a
  have hpair : ideleHilbertPairing hζ (b ^ n) a = 1 := by
    rw [map_pow, MonoidHom.pow_apply, coeff_pow]
  rw [hpair, map_one, one_mul] at hmul
  change L hne (e (b ^ n)) * L hne (e a) = L hne (e (b ^ n * a)) at hmul
  have hm : (m : E) = L hne (e (b ^ n)) := by
    change L hne ((e b) ^ n) = L hne (e (b ^ n))
    rw [map_pow]
  change ((W (e (b ^ n * a)))⁻¹ : ℂˣ) * F (L hne (e (b ^ n * a)) * g) = _
  rw [← hmul, ← hm, mul_assoc, hF, map_mul e, map_mul W, mul_inv_rev, Units.val_mul,
    mul_assoc, ← mul_assoc (↑(W (e (b ^ n)))⁻¹ : ℂ), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
