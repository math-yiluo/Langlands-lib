import Langlands.Endoscopy.Generic.TraceModulus
import Langlands.Endoscopy.Generic.IsometryModulusProof

/-! # The trace pairing and the infinitesimal centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
namespace TracePairing

variable {F : Type} [Field F] {A : Type} [Ring A] [Algebra F A]
  {V : Type} [AddCommGroup V] [Module F V]

private theorem intertwine (tr : A →ₗ[F] F) (hc : ∀ a c, tr (a * c) = tr (c * a))
    {a c u : A} (hu : IsUnit u) (h : a * u = u * c) : tr a = tr c := by
  calc
    tr a = tr (a * u * Ring.inverse u) := by rw [Ring.mul_inverse_cancel_right _ _ hu]
    _ = tr (Ring.inverse u * (u * c)) := by rw [h, hc]
    _ = tr c := by rw [Ring.inverse_mul_cancel_left _ _ hu]

private theorem restrict_trace [CharZero F] (b : A) (σ : A →+ A) (tr : A →ₗ[F] F)
    (hb : IsUnit b) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hσ : Function.Involutive σ) (hs : σ b = b ∨ σ b = -b)
    (hc : ∀ a c, tr (a * c) = tr (c * a)) (ht : ∀ a, tr (σ a) = tr a)
    (hn : ∀ a, (∀ c, tr (a * c) = 0) → a = 0)
    (a : A) (ha : σ a * b + b * a = 0)
    (h : ∀ v, σ v * b + b * v = 0 → tr (a * v) = 0) : a = 0 := by
  apply hn a
  intro z
  let w := Ring.inverse b * (σ z * b)
  have hw : b * w = σ z * b := Ring.mul_inverse_cancel_left _ _ hb
  have hw' : σ w * b = b * z := by
    have he := congrArg σ hw
    rw [hm b w, hm (σ z) b, hσ z] at he
    rcases hs with hs | hs
    · rwa [hs] at he
    · simpa only [hs, mul_neg, neg_mul, neg_inj] using he
  have hv : σ (z - w) * b + b * (z - w) = 0 := by
    rw [map_sub, sub_mul, mul_sub, hw', hw]
    abel
  have he : tr (a * w) = - tr (a * z) := by
    calc
      tr (a * w) = tr (σ (a * w)) := (ht _).symm
      _ = tr (z * -a) := by
        apply intertwine tr hc hb
        rw [hm, mul_assoc, eq_neg_of_add_eq_zero_left ha, mul_neg, ← mul_assoc, hw',
          mul_neg z, mul_neg b, mul_assoc]
      _ = -tr (a * z) := by rw [mul_neg, map_neg, hc]
  have hz := h (z - w) hv
  rw [mul_sub, map_sub, he, sub_neg_eq_add, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private theorem skew_comm (b : A) (σ : A →+ A) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    {x y : A} (hx : σ x * b + b * x = 0) (hy : σ y * b + b * y = 0) :
    σ (x * y - y * x) * b + b * (x * y - y * x) = 0 := by
  have h (v w : A) (hv : σ v * b + b * v = 0) (hw : σ w * b + b * w = 0) :
      σ (v * w) * b = b * (w * v) := by
    rw [hm, mul_assoc, eq_neg_of_add_eq_zero_left hv, mul_neg, ← mul_assoc,
      eq_neg_of_add_eq_zero_left hw, neg_mul, neg_neg, mul_assoc]
  rw [map_sub, sub_mul, h x y hx hy, h y x hy hx, mul_sub]
  abel

private def form (tr : A →ₗ[F] F) (i : V →ₗ[F] A) : V →ₗ[F] LinearMap.BilinForm F V :=
  LinearMap.mk₂ F (fun x y => tr.comp ((LinearMap.mulLeft F (i x * i y - i y * i x)).comp i))
    (by intros; ext; simp [add_mul, mul_add, sub_mul]; abel)
    (by intros; ext; simp [← smul_sub])
    (by intros; ext; simp [add_mul, mul_add, sub_mul]; abel)
    (by intros; ext; simp [← smul_sub])

private theorem invariant {G : Type*} [Group G] [MulAction G V] (ρ : G →* A)
    (tr : A →ₗ[F] F) (i : V →ₗ[F] A) (hc : ∀ a c, tr (a * c) = tr (c * a))
    (ha : ∀ g y, i (g • y) * ρ g = ρ g * i y) (u : G) (x y z : V) :
    form tr i (u • x) (u • y) (u • z) = form tr i x y z := by
  change tr ((i (u • x) * i (u • y) - i (u • y) * i (u • x)) * i (u • z)) =
    tr ((i x * i y - i y * i x) * i z)
  apply intertwine tr hc ((Group.isUnit u).map ρ)
  have h (a c : V) : i (u • a) * i (u • c) * ρ u = ρ u * (i a * i c) := by
    rw [mul_assoc, ha, ← mul_assoc, ha, mul_assoc]
  rw [mul_assoc, ha, ← mul_assoc, sub_mul, h, h, ← mul_sub, mul_assoc]

end TracePairing

open TracePairing

/-- The commutator trace form supplies the radical criterion. -/
theorem traceModulus : TraceModulusStatement := by
  intro F _ _ _ _ V _ _ _ _ A _ _ _ G _ _ _ _ _ _ _ _ _ _ b σ ρ i tr x hb h1 hm hσ hs hc ht hn
    hr hj hρ hi ha hu
  let ω := form tr i
  have halt : (ω x).IsAlt := by
    intro y
    change tr ((i x * i y - i y * i x) * i y) = 0
    rw [sub_mul, map_sub, mul_assoc (i y), hc (i y), sub_self]
  have hk (y : V) : y ∈ LinearMap.ker (ω x) ↔ i y * i x = i x * i y := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hy
      have hi' (v : V) := (hi (i v)).mp ⟨v,rfl⟩
      symm
      apply sub_eq_zero.mp
      apply restrict_trace b σ tr hb hm hσ hs hc ht hn _ (skew_comm b σ hm (hi' x) (hi' y))
      intro v hv
      obtain ⟨z,rfl⟩ := (hi v).mpr hv
      exact DFunLike.congr_fun hy z
    · intro h
      ext z
      change tr ((i x * i y - i y * i x) * i z) = 0
      rw [h, sub_self, zero_mul, map_zero]
  let D := (LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i
  have hker : LinearMap.ker D = LinearMap.ker (ω x) := by
    ext y
    rw [hk, LinearMap.mem_ker]
    change i x * i y - i y * i x = 0 ↔ _
    exact sub_eq_zero.trans eq_comm
  rw [← D.quotKerEquivRange.finrank_eq, hker]
  exact isometryModulus b σ ρ i ω x hb h1 hm hr hj hρ hi ha halt (invariant ρ tr i hc ha) hk hu

end Langlands.Endoscopy.Generic
