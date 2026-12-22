import Langlands.Endoscopy.Rigid.Global.ShapiroSection
import Langlands.GroupTheory.CocycleExtension

/-! # Shapiro cochains and comparison of sections

The degree-two construction in Kaletha, *Global rigid inner forms*,
§3.5 and Appendix B, in coordinates for the induced module.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.ShapiroSection

variable {G D A : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
  [CommGroup A] [MulDistribMulAction D A] {δ : D →ₜ* G}
  (s u : ShapiroSection δ) (c : NormalizedTwoCocycle D A)

/-- The homogeneous cocycle associated with a normalized factor set. -/
def homogeneous (a b d : D) : A := a • c (a⁻¹ * b, b⁻¹ * d)

omit [TopologicalSpace D] in
theorem homogeneous_mul (h a b d : D) :
    homogeneous c (h * a) (h * b) (h * d) = h • homogeneous c a b d := by
  simp only [homogeneous, mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_smul]

omit [TopologicalSpace D] in
theorem homogeneous_cocycle (a b d e : D) :
    homogeneous c a d e * homogeneous c a b d = homogeneous c b d e * homogeneous c a b e := by
  have h := congrArg (fun x => a • x) (c.cocycle (a⁻¹ * b) (b⁻¹ * d) (d⁻¹ * e))
  simp only [mul_assoc, mul_inv_cancel_left, smul_mul', ← mul_smul] at h
  exact h

/-- Shapiro in degree one, evaluated at `t` in the induced module. -/
def oneCochain (b : D → A) (σ t : G) : A := s.r t • b ((s.r t)⁻¹ * s.r (t * σ))

/-- Shapiro in degree two, evaluated at `t` in the induced module. -/
def two (σ τ t : G) : A := homogeneous c (s.r t) (s.r (t * σ)) (s.r (t * (σ * τ)))

theorem oneCochain_equivariant (b : D → A) (σ t : G) (d : D) :
    s.oneCochain b σ (δ d * t) = d • s.oneCochain b σ t := by
  simp only [oneCochain, mul_assoc, s.equivariant, mul_inv_rev, inv_mul_cancel_left, mul_smul]

theorem two_equivariant (σ τ t : G) (d : D) : s.two c σ τ (δ d * t) = d • s.two c σ τ t := by
  simp only [two, mul_assoc, s.equivariant, homogeneous_mul]

theorem two_restrict (d e : D) : s.two c (δ d) (δ e) 1 = c (d, e) := by
  simp only [two, one_mul, ← map_mul, s.retract, s.one, homogeneous, inv_one,
    inv_mul_cancel_left, one_smul]

theorem two_normalized (t : G) : s.two c 1 1 t = 1 := by
  simp only [two, mul_one, homogeneous, inv_mul_cancel, c.normalized, smul_one]

/-- Right translation of the evaluation coordinate is the global group action. -/
theorem two_cocycle (σ τ υ t : G) :
    s.two c (σ * τ) υ t * s.two c σ τ t = s.two c τ υ (t * σ) * s.two c σ (τ * υ) t := by
  simp only [two, mul_assoc]
  exact homogeneous_cocycle c _ _ _ _

theorem two_congr (c' : NormalizedTwoCocycle D A) (b : D → A)
    (h : ∀ d e, c (d, e) * b (d * e) = b d * (d • b e) * c' (d, e)) (σ τ t : G) :
    s.two c σ τ t * s.oneCochain b (σ * τ) t =
      s.oneCochain b σ t * s.oneCochain b τ (t * σ) * s.two c' σ τ t := by
  have e := congrArg (fun x => s.r t • x)
    (h ((s.r t)⁻¹ * s.r (t * σ)) ((s.r (t * σ))⁻¹ * s.r (t * (σ * τ))))
  simp only [smul_mul', ← mul_smul, mul_assoc, mul_inv_cancel_left] at e
  simpa only [two, homogeneous, oneCochain, mul_assoc] using e

/-- Comparison cochain for two retractions, in homogeneous coordinates. -/
def change (σ t : G) : A :=
  homogeneous c (s.r t) (s.r (t * σ)) (u.r t) /
    homogeneous c (s.r (t * σ)) (u.r t) (u.r (t * σ))

theorem change_equivariant (σ t : G) (d : D) :
    s.change u c σ (δ d * t) = d • s.change u c σ t := by
  simp only [change, mul_assoc, s.equivariant, u.equivariant, homogeneous_mul, smul_div']

omit [TopologicalSpace D] in
private theorem change_aux (a b d x y z : D) :
    homogeneous c a b d * (homogeneous c a d x / homogeneous c d x z) =
      homogeneous c a b x / homogeneous c b x y * (homogeneous c b d y / homogeneous c d y z) *
        homogeneous c x y z := by
  rw [← mul_div_assoc, ← mul_div_mul_comm, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  calc
    _ = homogeneous c a d x * homogeneous c a b d *
        homogeneous c b x y * homogeneous c d y z := by ac_rfl
    _ = homogeneous c a b x * (homogeneous c b x y * homogeneous c b d x) *
        homogeneous c d y z := by rw [homogeneous_cocycle]; ac_rfl
    _ = homogeneous c a b x * homogeneous c b d y *
        (homogeneous c d y z * homogeneous c d x y) := by
      rw [homogeneous_cocycle c b d x y]; ac_rfl
    _ = _ := by rw [homogeneous_cocycle c d x y z, ← mul_assoc]

/-- The quotient of the two Shapiro factor sets is the differential of `change`. -/
theorem change_spec (σ τ t : G) :
    s.two c σ τ t * s.change u c (σ * τ) t =
      s.change u c σ t * s.change u c τ (t * σ) * u.two c σ τ t := by
  simp only [two, change, mul_assoc t σ τ]
  exact change_aux c _ _ _ _ _ _

section Continuity

variable [IsTopologicalGroup G] [IsTopologicalGroup D] [TopologicalSpace A]
  [ContinuousSMul D A] {X : Type*} [TopologicalSpace X]

theorem continuous_homogeneous (hc : Continuous c) {a b d : X → D}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
    Continuous fun x => homogeneous c (a x) (b x) (d x) :=
  ha.smul (hc.comp ((ha.inv.mul hb).prodMk (hb.inv.mul hd)))

theorem continuous_oneCochain {b : D → A} (hb : Continuous b) {σ t : X → G}
    (hσ : Continuous σ) (ht : Continuous t) : Continuous fun x => s.oneCochain b (σ x) (t x) :=
  (s.continuous.comp ht).smul
    (hb.comp ((s.continuous.comp ht).inv.mul (s.continuous.comp (ht.mul hσ))))

theorem continuous_two (hc : Continuous c) {σ τ t : X → G}
    (hσ : Continuous σ) (hτ : Continuous τ) (ht : Continuous t) :
    Continuous fun x => s.two c (σ x) (τ x) (t x) :=
  continuous_homogeneous c hc (s.continuous.comp ht) (s.continuous.comp (ht.mul hσ))
    (s.continuous.comp (ht.mul (hσ.mul hτ)))

theorem continuous_change [IsTopologicalGroup A] (hc : Continuous c) {σ t : X → G}
    (hσ : Continuous σ) (ht : Continuous t) : Continuous fun x => s.change u c (σ x) (t x) :=
  (continuous_homogeneous c hc (s.continuous.comp ht) (s.continuous.comp (ht.mul hσ))
    (u.continuous.comp ht)).div' (continuous_homogeneous c hc (s.continuous.comp (ht.mul hσ))
      (u.continuous.comp ht) (u.continuous.comp (ht.mul hσ)))

end Continuity

end Langlands.Endoscopy.Rigid.Global.ShapiroSection
