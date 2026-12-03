import Langlands.Global.ArchimedeanCompact
import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Group

/-! # Hausdorff arithmetic quotients of the Harris domain -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Set Topology
open scoped Matrix

universe v

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "ν" => AlgebraInvolution.multiplier σ
local notation "J" => signatureMatrix n (n - 1)

private theorem harrisInvolution_eq_star (a : M) (ha : a d * J = J * a d) :
    σ a = star a := by
  funext i
  let r := if i = d then n - 1 else n
  change signatureMatrix n r * star (a i) * signatureMatrix n r = star (a i)
  by_cases hi : i = d
  · subst i
    simp only [r, ite_eq_left rfl]
    have h := congrArg star ha
    simp only [star_mul, signatureMatrix_star] at h
    rw [h, mul_assoc, signatureMatrix_sq, mul_one]
  · have hJ : signatureMatrix n r = 1 := by
      simp [r, hi, signatureMatrix]
    rw [hJ, one_mul, mul_one]

/-- The multiplier-one part of the Harris stabilizer is compact in its actual topology. -/
theorem compactSpace_harrisUnitaryCompact : CompactSpace Kc := by
  let S : Set M := {a | a d * J = J * a d}
  have hS : IsClosed S := isClosed_eq ((continuous_apply d).mul_const _)
    ((continuous_apply d).const_mul _)
  have hU : IsCompact (unitary M : Set M) := by
    rw [Pi.unitary_eq]
    exact isCompact_univ_pi fun _ => Global.isCompact_unitaryMatrix ℂ n
  let U := (unitary M : Set M) ∩ S
  let : CompactSpace U := isCompact_iff_compactSpace.mp (hU.inter_right hS)
  let u (a : U) : Mˣ := Unitary.toUnits ⟨a.val, a.property.1⟩
  have hu : ∀ a : U, u a ∈ (σ).unitary := by
    intro a
    rw [(σ).mem_unitary_iff]
    change a.val * σ a.val = 1
    rw [harrisInvolution_eq_star n I d a.val a.property.2]
    exact (Unitary.mem_iff.mp a.property.1).2
  let f (a : U) : Kc := ⟨⟨u a, hu a⟩, mem_harrisKInfinity_of_commute d a.property.2⟩
  have hf : Continuous f := by
    apply (Continuous.subtype_mk _ _).subtype_mk
    change Continuous u
    exact Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.star⟩
  refine Function.Surjective.compactSpace hf fun k => ?_
  let a : M := k.val.val
  have hk := harrisKInfinity_commute n I d (show (σ).unitaryInclusion k.val ∈ K∞ from k.property)
  change a d * J = J * a d at hk
  have ha : a ∈ unitary M := by
    apply (Units.isUnit k.val.val).mem_unitary_iff_mul_star_self.mpr
    rw [← harrisInvolution_eq_star n I d a hk]
    exact ((σ).mem_unitary_iff k.val.val).mp k.val.property
  exact ⟨⟨a, ha, hk⟩, Subtype.ext (Subtype.ext (Units.ext rfl))⟩

private def centralFactor : Gℝ →* Gℝ :=
  (harrisSplitCentralScalar n I d).comp (harrisAbsMultiplierRoot n I d)

/-- Remove the positive split scalar `√|ν|` from a real Harris similitude. -/
def harrisNormalizeMultiplier : Gℝ →* Gℝ where
  toFun g := (centralFactor n I d g)⁻¹ * g
  map_one' := by simp
  map_mul' x y := by
    change (centralFactor n I d (x * y))⁻¹ * (x * y) =
      ((centralFactor n I d x)⁻¹ * x) * ((centralFactor n I d y)⁻¹ * y)
    rw [map_mul, mul_inv_rev]
    have h₁ := ((harrisSplitCentralScalar_commute n I d
      (harrisAbsMultiplierRoot n I d y) (centralFactor n I d x)⁻¹).inv_left).eq
    have h₂ := ((harrisSplitCentralScalar_commute n I d
      (harrisAbsMultiplierRoot n I d y) x).inv_left).eq
    change (centralFactor n I d y)⁻¹ * (centralFactor n I d x)⁻¹ =
      (centralFactor n I d x)⁻¹ * (centralFactor n I d y)⁻¹ at h₁
    change (centralFactor n I d y)⁻¹ * x = x * (centralFactor n I d y)⁻¹ at h₂
    rw [← mul_assoc, h₁, mul_assoc, mul_assoc, ← mul_assoc _ x, h₂]
    simp only [mul_assoc]

theorem continuous_harrisNormalizeMultiplier : Continuous (harrisNormalizeMultiplier n I d) := by
  have hc : Continuous fun g : Gℝ => (ν g : ℝ) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  have hr : Continuous (harrisAbsMultiplierRoot n I d) := by
    have h : Continuous fun g : Gℝ => ((harrisAbsMultiplierRoot n I d g : ℝˣ) : ℝ) :=
      Real.continuous_sqrt.comp (continuous_abs.comp hc)
    refine Units.continuous_iff.mpr ⟨h, ?_⟩
    simpa only [Function.comp_def, map_inv] using h.comp continuous_inv
  have hs : Continuous (harrisSplitCentralScalar n I d) :=
    (((continuous_algebraMap ℝ M).units_map _).prodMk (continuous_id.pow 2)).subtype_mk _
  exact (hs.comp hr).inv.mul continuous_id

theorem abs_multiplier_harrisNormalizeMultiplier (g : Gℝ) :
    |(ν (harrisNormalizeMultiplier n I d g) : ℝ)| = 1 := by
  let c : ℝ := (ν g : ℝ)
  have hc : |c| ≠ 0 := abs_ne_zero.mpr (Units.ne_zero (ν g))
  change |(ν ((harrisSplitCentralScalar n I d _)⁻¹ * g) : ℝ)| = 1
  rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, abs_mul, abs_inv]
  change |(√|c| ^ 2 : ℝ)|⁻¹ * |c| = 1
  rw [Real.sq_sqrt (abs_nonneg c), abs_abs, inv_mul_cancel₀ hc]

private theorem normalize_eq_self {g : Gℝ} (hg : |(ν g : ℝ)| = 1) :
    harrisNormalizeMultiplier n I d g = g := by
  have h : harrisAbsMultiplierRoot n I d g = 1 := by
    apply Units.ext
    change √|(ν g : ℝ)| = (1 : ℝ)
    rw [hg, Real.sqrt_one]
  change (harrisSplitCentralScalar n I d _)⁻¹ * g = g
  rw [h, map_one, inv_one, one_mul]

private theorem mk_normalize (g : Gℝ) :
    (QuotientGroup.mk (harrisNormalizeMultiplier n I d g) : Gℝ ⧸ K∞) = QuotientGroup.mk g := by
  change (QuotientGroup.mk ((harrisSplitCentralScalar n I d _)⁻¹ * g) : Gℝ ⧸ K∞) = _
  rw [((harrisSplitCentralScalar_commute n I d
    (harrisAbsMultiplierRoot n I d g) g).inv_left).eq]
  exact QuotientGroup.mk_mul_of_mem g ((K∞).inv_mem (harrisSplitCentralScalar_mem n I d _))

/-- A closed subgroup of absolute multiplier one has Hausdorff orbit quotient
on the full Harris domain. -/
theorem t2Space_harrisArithmeticQuotient (hn : 0 < n) (Γ : Subgroup Gℝ)
    (hΓ : IsClosed (Γ : Set Gℝ)) (hν : ∀ g ∈ Γ, |(ν g : ℝ)| = 1) :
    T2Space (Quotient (MulAction.orbitRel Γ (Gℝ ⧸ K∞))) := by
  let p : Gℝ → Gℝ ⧸ K∞ := QuotientGroup.mk
  let q := Quotient.mk (MulAction.orbitRel Γ (Gℝ ⧸ K∞))
  have hq : IsOpenQuotientMap (q ∘ p) :=
    MulAction.isOpenQuotientMap_quotientMk.comp QuotientGroup.isOpenQuotientMap_mk
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  let m := harrisNormalizeMultiplier n I d
  let j (k : Kc) : Gℝ := (σ).unitaryInclusion k.val
  let f (z : (Gℝ × Gℝ) × Kc) : Gℝ := m z.1.2 * (j z.2)⁻¹ * (m z.1.1)⁻¹
  have hm := continuous_harrisNormalizeMultiplier n I d
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
  have hf : Continuous f :=
    ((hm.comp continuous_fst.snd).mul (hj.comp continuous_snd).inv).mul
      (hm.comp continuous_fst.fst).inv
  let := compactSpace_harrisUnitaryCompact n I d
  have hc := isClosedMap_fst_of_compactSpace _ (hΓ.preimage hf)
  convert hc using 1
  ext ⟨x, y⟩
  change q (p x) = q (p y) ↔ (x, y) ∈ Prod.fst '' (f ⁻¹' (Γ : Set Gℝ))
  have h : (x, y) ∈ Prod.fst '' (f ⁻¹' (Γ : Set Gℝ)) ↔
      ∃ k : Kc, m y * (j k)⁻¹ * (m x)⁻¹ ∈ Γ := by
    constructor
    · rintro ⟨⟨_, k⟩, hk, rfl⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨((x, y), k), hk, rfl⟩
  rw [h, eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hy⟩
    change p (γ.val * x) = p y at hy
    let k : K∞ := ⟨(γ.val * x)⁻¹ * y, QuotientGroup.eq.mp hy⟩
    have he : y = γ.val * x * k.val := by
      change y = (γ.val * x) * ((γ.val * x)⁻¹ * y)
      group
    have hy' := congrArg m he
    rw [map_mul, map_mul, normalize_eq_self n I d (hν γ.val γ.property)] at hy'
    refine ⟨harrisKInfinityUnitaryProjection n I d hn k, ?_⟩
    have hjk : j (harrisKInfinityUnitaryProjection n I d hn k) = m k.val :=
      harrisKInfinityUnitaryProjection_inclusion n I d hn k
    rw [hjk, hy']
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using γ.property
  · rintro ⟨k, hk⟩
    let γ : Γ := ⟨m y * (j k)⁻¹ * (m x)⁻¹, hk⟩
    refine ⟨γ, ?_⟩
    calc
      γ • p x = γ • p (m x) := congrArg (γ • ·) (mk_normalize n I d x).symm
      _ = p (m y * (j k)⁻¹) := by
        change p ((m y * (j k)⁻¹ * (m x)⁻¹) * m x) = _
        rw [inv_mul_cancel_right]
      _ = p (m y) := QuotientGroup.mk_mul_of_mem _ ((K∞).inv_mem k.property)
      _ = p y := mk_normalize n I d y

end Langlands.Shimura
