import Langlands.GroupScheme.Examples.SU3RootQuotientDepth

/-! # The two-factor depth set in unitary root coordinates -/

noncomputable section

universe u v

open scoped Pointwise

namespace Langlands.GroupScheme.SU3Root

open Parameters

variable {A : Type u} [Field A] {c : RingInvolution A}
  (ω : AddValuation A (WithTop ℝ)) (hω : ∀ x : A, ω (c.bar x) = ω x)

private theorem le_add_halfTop_iff (r q : ℝ) (x : WithTop ℝ) :
    (r : WithTop ℝ) ≤ x + halfTop (q : WithTop ℝ) ↔
      ((r - q / 2 : ℝ) : WithTop ℝ) ≤ x := by
  cases x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    rw [halfTop_coe, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

/-- In the range `s ≤ 2r`, the two-factor unitary root depth set is
described by the best possible depth in the first-coordinate coset
and by a bound on the actual second coordinate. -/
theorem mem_filtration_mul_centralFiltration_iff {t : A} (ht : t + c.bar t = 1)
    (hmax : ∀ y : A, y + c.bar y = 1 → ω y ≤ ω t)
    {q : ℝ} (hq : ω t = (q : WithTop ℝ)) {r s : ℝ} (hrs : s ≤ 2 * r)
    (p : Parameters c) :
    p ∈ (filtration ω hω r : Set (Parameters c)) * centralFiltration ω hω s ↔
      ((r - q / 2 : ℝ) : WithTop ℝ) ≤ ω p.first ∧ (s : WithTop ℝ) ≤ ω p.second := by
  have hlift (x : A) :
      Parameters.liftOfTraceOne ht x ∈ filtration ω hω r ↔
        ((r - q / 2 : ℝ) : WithTop ℝ) ≤ ω x := by
    rw [mem_filtration_iff_depth, Parameters.depthA_liftOfTraceOne ω hω, hq,
      le_add_halfTop_iff]
  constructor
  · rintro ⟨u, hu, z, hz, rfl⟩
    have hfirst : (u * z).first = u.first := by simp [hz.1]
    have hsecond : (u * z).second = u.second + z.second := by simp [second_mul, hz.1]
    refine ⟨?_, ?_⟩
    · rw [hfirst, ← hlift]
      by_cases hu₀ : u.first = 0
      · rw [hlift, hu₀, ω.map_zero]
        exact le_top
      · apply (mem_filtration_iff_depth ω hω _ _).mpr
        exact ((mem_filtration_iff_depth ω hω _ _).mp hu).trans
          (Parameters.depthA_le_liftOfTraceOne ω ht hmax u hu₀)
    · rw [hsecond]
      exact ω.map_le_add ((WithTop.coe_le_coe.mpr hrs).trans hu) hz.2
  · rintro ⟨hp₁, hp₂⟩
    let u := Parameters.liftOfTraceOne ht p.first
    let z := u⁻¹ * p
    have hsplit : u * z = p := mul_inv_cancel_left u p
    have hzero : z.first = 0 := by simp [z, u]
    have hsec : p.second = u.second + z.second := by
      rw [← hsplit, second_mul, hzero, map_zero, mul_zero, add_zero]
    have hu : u ∈ filtration ω hω r := (hlift _).mpr hp₁
    have hzs : z.second = p.second - u.second := by rw [hsec]; ring
    refine ⟨u, hu, z, ⟨hzero, ?_⟩, hsplit⟩
    rw [hzs]
    exact ω.map_le_sub hp₂ ((WithTop.coe_le_coe.mpr hrs).trans hu)

variable {B : Type v} [Field B] {d : RingInvolution B}
  (ν : AddValuation B (WithTop ℝ)) (hν : ∀ y : B, ν (d.bar y) = ν y)

/-- The two-factor depth set is reflected by a coordinate embedding
scaling the valuations and the maximal trace-one value. -/
theorem mem_filtration_mul_centralFiltration_map_iff
    (f : A →+* B) (hf : ∀ x, f (c.bar x) = d.bar (f x))
    {e : ℝ} (he : 0 < e)
    (hv : ∀ x : A, ∀ h : ℝ, (((e * h : ℝ) : WithTop ℝ) ≤ ν (f x)) ↔
      (h : WithTop ℝ) ≤ ω x)
    {t : A} {t' : B} (ht : t + c.bar t = 1) (ht' : t' + d.bar t' = 1)
    (hmax : ∀ y : A, y + c.bar y = 1 → ω y ≤ ω t)
    (hmax' : ∀ y : B, y + d.bar y = 1 → ν y ≤ ν t')
    {q : ℝ} (hq : ω t = (q : WithTop ℝ))
    (hq' : ν t' = ((e * q : ℝ) : WithTop ℝ)) {r s : ℝ} (hrs : s ≤ 2 * r)
    (p : Parameters c) :
    Parameters.map f hf p ∈
        (filtration ν hν (e * r) : Set (Parameters d)) * centralFiltration ν hν (e * s) ↔
      p ∈ (filtration ω hω r : Set (Parameters c)) * centralFiltration ω hω s := by
  have hrs' : e * s ≤ 2 * (e * r) := by
    calc
      e * s ≤ e * (2 * r) := mul_le_mul_of_nonneg_left hrs he.le
      _ = 2 * (e * r) := by ring
  rw [mem_filtration_mul_centralFiltration_iff ν hν ht' hmax' hq' hrs',
    mem_filtration_mul_centralFiltration_iff ω hω ht hmax hq hrs,
    Parameters.first_map, Parameters.second_map,
    show e * r - e * q / 2 = e * (r - q / 2) by ring, hv, hv]

/-- Under a coordinate embedding that scales the valuations by `e > 0` and matches
maximal trace-one values, the two-factor depth set at depths `(r, s)` with `s ≤ 2r`
is the preimage of the two-factor depth set at depths `(e r, e s)`. -/
def TwoFactorDepthScalingStatement : Prop :=
  ∀ {A : Type u} [Field A] {c : RingInvolution A}
    (ω : AddValuation A (WithTop ℝ)) (hω : ∀ x : A, ω (c.bar x) = ω x)
    {B : Type v} [Field B] {d : RingInvolution B}
    (ν : AddValuation B (WithTop ℝ)) (hν : ∀ y : B, ν (d.bar y) = ν y)
    (f : A →+* B) (hf : ∀ x, f (c.bar x) = d.bar (f x)) {e : ℝ}, 0 < e →
    (∀ x : A, ∀ h : ℝ, (((e * h : ℝ) : WithTop ℝ) ≤ ν (f x)) ↔ (h : WithTop ℝ) ≤ ω x) →
    ∀ {t : A} {t' : B}, t + c.bar t = 1 → t' + d.bar t' = 1 →
    (∀ y : A, y + c.bar y = 1 → ω y ≤ ω t) → (∀ y : B, y + d.bar y = 1 → ν y ≤ ν t') →
    ∀ {q : ℝ}, ω t = (q : WithTop ℝ) → ν t' = ((e * q : ℝ) : WithTop ℝ) →
    ∀ {r s : ℝ}, s ≤ 2 * r → ∀ p : Parameters c,
      (Parameters.map f hf p ∈
          (filtration ν hν (e * r) : Set (Parameters d)) * centralFiltration ν hν (e * s) ↔
        p ∈ (filtration ω hω r : Set (Parameters c)) * centralFiltration ω hω s)

theorem twoFactorDepthScaling : TwoFactorDepthScalingStatement.{u, v} := by
  intro A _ c ω hω B _ d ν hν f hf e he hv t t' ht ht' hmax hmax' q hq hq' r s hrs p
  exact mem_filtration_mul_centralFiltration_map_iff ω hω ν hν f hf he hv ht ht' hmax hmax'
    hq hq' hrs p

end Langlands.GroupScheme.SU3Root
