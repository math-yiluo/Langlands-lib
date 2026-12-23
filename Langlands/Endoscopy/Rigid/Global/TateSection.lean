import Langlands.GroupTheory.CocycleExtension
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Coset coordinates for the two idèle components in Tate's construction

A normalized transversal gives the Shapiro cocycle on an orbit. An
explicit cochain compares the induction of a restricted cocycle to
the original cocycle viewed as a constant family on that orbit.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

variable {G D : Type*} [Group G] [Group D]

/-- A normalized choice of left coset representatives for an embedding. -/
structure TateSection (δ : D →* G) where
  inj : Function.Injective δ
  rep : G ⧸ δ.range → G
  proj : ∀ w, QuotientGroup.mk (rep w) = w
  one : rep (QuotientGroup.mk 1) = 1

namespace TateSection

variable {δ : D →* G}

open Classical in
/-- Choose a representative in every coset, using `1` in the identity coset. -/
def ofInjective (h : Function.Injective δ) : TateSection δ where
  inj := h
  rep w := if w = QuotientGroup.mk 1 then 1 else w.out
  proj w := by
    split
    · symm
      assumption
    · exact QuotientGroup.out_eq' w
  one := by simp

variable (s : TateSection δ)

private theorem exists_step (g : G) (w : G ⧸ δ.range) :
    ∃ d, δ d = (s.rep w)⁻¹ * (g * s.rep (g⁻¹ • w)) := by
  change (s.rep w)⁻¹ * (g * s.rep (g⁻¹ • w)) ∈ δ.range
  apply QuotientGroup.eq.mp
  change QuotientGroup.mk (s.rep w) = g • (QuotientGroup.mk (s.rep (g⁻¹ • w)) : G ⧸ δ.range)
  rw [s.proj, s.proj, smul_inv_smul]

/-- The element of the decomposition group comparing two representatives. -/
def step (g : G) (w : G ⧸ δ.range) : D := Classical.choose (s.exists_step g w)

theorem rep_step (g : G) (w : G ⧸ δ.range) :
    s.rep w * δ (s.step g w) = g * s.rep (g⁻¹ • w) := by
  rw [step, Classical.choose_spec (s.exists_step g w), mul_inv_cancel_left]

theorem step_one (w : G ⧸ δ.range) : s.step 1 w = 1 := by
  apply s.inj
  apply mul_left_cancel (a := s.rep w)
  rw [s.rep_step, map_one, inv_one, one_smul, one_mul, mul_one]

theorem step_mul (g h : G) (w : G ⧸ δ.range) :
    s.step (g * h) w = s.step g w * s.step h (g⁻¹ • w) := by
  apply s.inj
  apply mul_left_cancel (a := s.rep w)
  rw [s.rep_step, map_mul, ← mul_assoc (s.rep w), s.rep_step, mul_assoc g (s.rep _), s.rep_step,
    mul_inv_rev, mul_smul, mul_assoc]

theorem fixes (d : D) : (δ d)⁻¹ • (QuotientGroup.mk 1 : G ⧸ δ.range) = QuotientGroup.mk 1 := by
  change (QuotientGroup.mk ((δ d)⁻¹ * 1) : G ⧸ δ.range) = _
  rw [mul_one, ← map_inv]
  simpa only [one_mul] using QuotientGroup.mk_mul_of_mem (s := δ.range) (1 : G)
    (show δ d⁻¹ ∈ δ.range from ⟨_, rfl⟩)

theorem step_restrict (d : D) : s.step (δ d) (QuotientGroup.mk 1) = d := by
  apply s.inj
  have h := s.rep_step (δ d) (QuotientGroup.mk 1)
  rwa [fixes, s.one, one_mul, mul_one] at h

variable {A : Type*} [CommGroup A] [MulDistribMulAction G A]

section Induction

variable [MulDistribMulAction D A] (l : NormalizedTwoCocycle D A)

/-- The Shapiro two-cochain, with values in functions on the left coset space. -/
def two (g h : G) (w : G ⧸ δ.range) : A :=
  s.rep w • l (s.step g w, s.step h (g⁻¹ • w))

theorem two_restrict (d e : D) : s.two l (δ d) (δ e) (QuotientGroup.mk 1) = l (d, e) := by
  rw [two, fixes, s.step_restrict, s.step_restrict, s.one, one_smul]

theorem two_one (w : G ⧸ δ.range) : s.two l 1 1 w = 1 := by
  rw [two, s.step_one, l.one_left, smul_one]

theorem two_cocycle (ha : ∀ (d : D) (a : A), d • a = δ d • a) (g h k : G) (w : G ⧸ δ.range) :
    s.two l (g * h) k w * s.two l g h w =
      g • s.two l h k (g⁻¹ • w) * s.two l g (h * k) w := by
  simp only [two, s.step_mul, mul_inv_rev, mul_smul]
  rw [← smul_mul', l.cocycle, smul_mul', ha, ← mul_smul, s.rep_step, mul_smul]

/-- Apply the same transport to a local comparison cochain. -/
def induced (b : D → A) (g : G) (w : G ⧸ δ.range) : A :=
  s.rep w • b (s.step g w)

theorem two_congr (ha : ∀ (d : D) (a : A), d • a = δ d • a)
    (l' : NormalizedTwoCocycle D A) (b : D → A)
    (hb : ∀ d e, l (d, e) * b (d * e) = b d * (d • b e) * l' (d, e))
    (g h : G) (w : G ⧸ δ.range) :
    s.two l g h w * s.induced b (g * h) w =
      s.induced b g w * (g • s.induced b h (g⁻¹ • w)) * s.two l' g h w := by
  simp only [two, induced, s.step_mul]
  rw [← smul_mul', hb, smul_mul', smul_mul', ha, ← mul_smul, s.rep_step, mul_smul]

end Induction

variable (c : NormalizedTwoCocycle G A)

/-- Comparison of the original cocycle with induction after restriction. -/
def adjust (g : G) (w : G ⧸ δ.range) : A :=
  c (g, s.rep (g⁻¹ • w)) / c (s.rep w, δ (s.step g w))

theorem adjust_restrict (d : D) : s.adjust c (δ d) (QuotientGroup.mk 1) = 1 := by
  rw [adjust, fixes, s.one, c.one_left, c.one_right, div_one]

theorem adjust_one (w : G ⧸ δ.range) : s.adjust c 1 w = 1 := by
  rw [adjust, s.step_one, map_one, c.one_left, c.one_right, div_one]

theorem adjust_spec (g h : G) (w : G ⧸ δ.range) :
    c (g, h) * s.adjust c (g * h) w = s.adjust c g w * (g • s.adjust c h (g⁻¹ • w)) *
      (s.rep w • c (δ (s.step g w), δ (s.step h (g⁻¹ • w)))) := by
  simp only [adjust, s.step_mul, map_mul, mul_inv_rev, mul_smul, smul_div']
  rw [← mul_div_assoc, div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  rw [mul_comm (c (g, h)), c.cocycle, mul_assoc (_ * _), ← c.cocycle (s.rep w), s.rep_step]
  rw [← s.rep_step h]
  let x := s.rep w
  let y := s.rep (g⁻¹ • w)
  let p := δ (s.step g w)
  let q := δ (s.step h (g⁻¹ • w))
  let z := s.rep (h⁻¹ • g⁻¹ • w)
  calc
    _ = (g • c (h, z)) * c (x, p) * (g • c (y, q) * c (g, y * q)) := by ac_rfl
    _ = _ := by
      rw [← c.cocycle g y]
      dsimp only [x, y, z, p, q]
      ac_rfl

end TateSection

end Langlands.Endoscopy.Rigid.Global
