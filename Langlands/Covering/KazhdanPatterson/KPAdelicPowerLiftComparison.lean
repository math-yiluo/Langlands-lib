import Langlands.Covering.KazhdanPatterson.KPAdelicCorootDefect
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.TameIntegralSection
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # The root-power element as the canonical adelic power coroot -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField KTheory Langlands.Global
open Langlands.Geometry.Building.GeneralLinearParahoric (diagUnit transvectionUnit coe_diagUnit)
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "I" => inl (RestrictedProductCocycleData.cocycle D₀)
local notation "B" => ideleHilbertPairing hζ

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem conjugate_transvection (d : Fin r → (Adeles K)ˣ)
    {z : (D₀).cocycle.Extension} (hz : P z = diagUnit d)
    {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    MulAut.conj z (kpAdelicTransvectionLift D₀ hij t) =
      kpAdelicTransvectionLift D₀ hij ((d i : Adeles K) * t * ((d j)⁻¹ : (Adeles K)ˣ)) := by
  let a := algebraMap K (Adeles K) ((n : K)⁻¹)
  obtain ⟨y, hy⟩ := kpNumberFieldAdelicProjection_surjective D₀ (transvectionUnit hij (a * t))
  have hpy : P (MulAut.conj z y) =
      transvectionUnit hij (a * ((d i : Adeles K) * t * ((d j)⁻¹ : (Adeles K)ˣ))) := by
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hz, hy, diagUnit_conj_transvectionUnit]
    congr 1
    ring
  unfold kpAdelicTransvectionLift
  change MulAut.conj z (kpAdelicPowerOfLift D₀ (transvectionUnit hij (a * t))) =
    kpAdelicPowerOfLift D₀ (transvectionUnit hij (a * ((d i : Adeles K) * t * ((d j)⁻¹ : (Adeles K)ˣ))))
  rw [← hy, ← hpy, kpAdelicPowerOfLift_eq D₀ coefficient_pow,
    kpAdelicPowerOfLift_eq D₀ coefficient_pow, map_pow]

private theorem conjugate_weylRoot_of_sign {i j : Fin r} (hij : i ≠ j)
    {z : (D₀).cocycle.Extension} (hz : P z = kpSignMatrix K i) (x : Ideles K) :
    MulAut.conj z (kpAdelicWeylRootLift D₀ hij x) = kpAdelicWeylRootLift D₀ hij (-x) := by
  let d : Fin r → (Adeles K)ˣ := Pi.mulSingle i (-1)
  have hz' : P z = diagUnit d := by
    rw [hz]
    apply Units.ext
    rw [coe_diagUnit]
    rfl
  have hdi : d i = -1 := Pi.mulSingle_eq_same i _
  have hdj : d j = 1 := Pi.mulSingle_eq_of_ne hij.symm _
  have h₁ (t : Adeles K) :
      MulAut.conj z (kpAdelicTransvectionLift D₀ hij t) = kpAdelicTransvectionLift D₀ hij (-t) := by
    rw [conjugate_transvection hζ c hc ρ hJ s hs d hz' hij, hdi, hdj]
    simp
  have h₂ (t : Adeles K) :
      MulAut.conj z (kpAdelicTransvectionLift D₀ hij.symm t) =
        kpAdelicTransvectionLift D₀ hij.symm (-t) := by
    rw [conjugate_transvection hζ c hc ρ hJ s hs d hz' hij.symm, hdi, hdj]
    simp
  simp only [kpAdelicWeylRootLift, map_mul, h₁, h₂, inv_neg, Units.val_neg]

/-- Under local Hilbert-symbol compatibility, the two expressions for the
adelic power coroot give the same element of the inducing subgroup. -/
def KPAdelicPowerLiftComparisonStatement : Prop :=
  (∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ {i j : Fin r} (hij : i ≠ j) (x : Ideles K),
    kpRootPowerElement D₀ c coefficient_pow i j x = kpAdelicPowerCoroot D₀ c hij x

theorem kpAdelicPowerLiftComparison : KPAdelicPowerLiftComparisonStatement hζ c hc ρ hJ s hs := by
  intro hcoeff i j hij x
  let e := _root_.IdeleGroup.equivAdeleRingUnits (K := K)
  let a := e.symm x
  let b := e.symm (-1)
  let L (t : _root_.IdeleGroup K) := kpAdelicCorootLift D₀ hij (e t)
  let W := kpAdelicWeylRootLift D₀ hij
  have ha : e a = x := MulEquiv.apply_symm_apply _ _
  have hb : e b = -1 := MulEquiv.apply_symm_apply _ _
  have hL (t u : _root_.IdeleGroup K) : L t * L u = I (B t u) * L (t * u) :=
    kpAdelicCorootLift_mul hζ c hc ρ hJ s hs hcoeff hij t u
  have hLone : L 1 = 1 := by
    have h : L 1 * L 1 = L 1 := by
      simpa only [map_one, MonoidHom.one_apply, one_mul] using hL 1 1
    exact mul_right_cancel (h.trans (one_mul _).symm)
  have hWone : W 1 * W (-1) = 1 := by
    simpa only [L, map_one, kpAdelicCorootLift, W] using hLone
  have hpow (m : ℕ) : L a ^ m = I (B a a ^ m.choose 2) * L (a ^ m) := by
    induction m with
    | zero => simp [hLone]
    | succ m ih =>
      rw [pow_succ (L a), ih, mul_assoc, hL, ← mul_assoc, ← map_mul, map_pow,
        MonoidHom.pow_apply, ← pow_add, Nat.choose_succ_succ', Nat.choose_one_right,
        add_comm m, pow_succ a]
  obtain ⟨z, hz⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpSignMatrix K i)
  have hW (t : Ideles K) : MulAut.conj z (W t) = W (-t) :=
    conjugate_weylRoot_of_sign hζ c hc ρ hJ s hs hij hz t
  have hconj_mul : MulAut.conj z (L a) * L b = L (a * b) := by
    change MulAut.conj z (W (e a) * W (-1)) * (W (e b) * W (-1)) =
      W (e (a * b)) * W (-1)
    rw [map_mul (MulAut.conj z), hW, hW, neg_neg, map_mul e, hb, mul_neg_one,
      mul_assoc, ← mul_assoc (W 1), hWone, one_mul]
  have hconj : MulAut.conj z (L a) = (I (B a b))⁻¹ * L a := by
    apply mul_right_cancel (b := L b)
    rw [hconj_mul, mul_assoc, hL, ← mul_assoc, inv_mul_cancel, one_mul]
  have hcomm : ⁅L a, z⁆ = I (B a b) := by
    calc
      ⁅L a, z⁆ = L a * (MulAut.conj z (L a))⁻¹ := by
        simp only [commutatorElement_def, MulAut.conj_apply, mul_inv_rev, inv_inv, mul_assoc]
      _ = I (B a b) := by
        rw [hconj, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hcancel : B a a * B a b = 1 := by
    have h := ideleHilbertPairing_neg_one_mul_self hζ a
    change B (b * a) a = 1 at h
    rw [ideleHilbertPairing_swap hζ a (b * a), inv_eq_one, map_mul] at h
    exact (mul_comm _ _).trans h
  have hproj : P (L a) = kpCorootMatrix i j x := by
    change P (kpAdelicCorootLift D₀ hij (e a)) = _
    rw [ha, kpAdelicCorootLift_projects]
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpAdelicCorootCoordinates i j x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpCorootTuple i j x)
    congr 1
    funext k
    by_cases hki : k = i
    · subst k
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne hij]
    by_cases hkj : k = j
    · subst k
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, hij.symm]
    simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, hki, hkj]
  apply Subtype.ext
  change kpRootPowerLift D₀ (kpSignMatrix K i) (kpCorootMatrix i j x) =
    kpAdelicCorootLift D₀ hij (x ^ n)
  rw [← hz, ← hproj, kpRootPowerLift_eq D₀ coefficient_pow, hpow, hcomm, ← Nat.choose_two_right,
    ← map_pow I, mul_assoc,
    Subgroup.mem_center_iff.mp ((D₀).cocycle.inl_mem_center (B a b ^ n.choose 2)),
    ← mul_assoc, ← map_mul, ← mul_pow, hcancel, one_pow, map_one, one_mul]
  change kpAdelicCorootLift D₀ hij (e (a ^ n)) = _
  rw [map_pow, ha]

/-- On the divisor of the root character, the twisted inducing character
is trivial on the canonical power coroots for that root. -/
theorem kpEisensteinTwist_powerCoroot_eq_one_of_divisor
    (hcoeff : ∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    {i j : Fin r} (hij : i ≠ j) {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ)
    {ν : Fin r → ℂ}
    (hdiv : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1)
    (x : Ideles K) :
    kpEisensteinTwist D₀ c ν ω (kpAdelicPowerCoroot D₀ c hij x) = 1 := by
  have hl := kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff hij x
  apply Units.ext
  rw [kpEisensteinTwist_powerCoroot, Units.val_mul, ← hl, ← hχ.onIdeles_eq D₀ c coefficient_pow]
  change (χ.onIdeles x : ℂ) * ((HeckeCharacter.normPower K _).onIdeles x : ℂ) = 1
  rw [HeckeCharacter.normPower_onIdeles]
  exact hdiv x

end Langlands.KazhdanPatterson.WeilHilbertSymbol
