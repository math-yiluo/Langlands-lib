import Langlands.Endoscopy.EllipticSL2.RealProductRows
import Langlands.Endoscopy.EllipticSL2.RealConeOrbitalTransfer

/-! # The Jordan orbital coefficients of finite products of real elliptic transfers -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

/-- The positive Jordan orbit has label `true`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at *

variable {I J : Type*} {d : I → ℝ} {z : J → Points d}
  (hz : ∀ j i, (z j i).val.val.im = 0)

/-- Each central tuple, coordinate and sign has its own quotient normalization. -/
abbrev Measures (hz : ∀ j i, (z j i).val.val.im = 0) :=
  ∀ j i b, JordanMeasure (re_sq (hz j i)) (sign_sq b)

variable (A : Measures hz) [Fintype I] [DecidableEq I] [Fintype J]

/-- An arbitrary weighted sum over central tuples and all patterns of signs. -/
def orbitalSum (p : J → (I → Bool) → ℂ) (f : I → groupTests) : ℂ :=
  ∑ j, ∑ b : I → Bool, p j b * ∏ i, (A j i (b i)).orbit (f i)

omit [Fintype I] [DecidableEq I] [Fintype J] in
include hz in
private theorem identify (hinj : Function.Injective z) {j k : J} {b r : I → Bool}
    (h : ∀ i, (z k i).val.val.re = (z j i).val.val.re ∧ sign (r i) = sign (b i)) :
    k = j ∧ r = b := by
  refine ⟨hinj (funext fun i => ?_), funext fun i => sign_injective (h i).2⟩
  exact Subtype.ext (Units.ext (QuadraticAlgebra.ext (h i).1 ((hz k i).trans (hz j i).symm)))

/-- Pure tensors distinguish all the measured products, even when two central
points agree in some coordinates. -/
theorem orbitalSum_injective (hinj : Function.Injective z) :
    Function.Injective (orbitalSum hz A) := by
  classical
  intro p q he
  funext j b
  choose f hf hg using fun i => exists_isolating (re_sq (hz j i)) (sign_sq (b i))
  have hzero (k : J) (r : I → Bool) (hn : k ≠ j ∨ r ≠ b) :
      (∏ i, (A k i (r i)).orbit (f i)) = 0 := by
    by_contra h
    have hi : k = j ∧ r = b := by
      apply identify hz hinj
      intro i
      by_contra ho
      have hd : (z k i).val.val.re ≠ (z j i).val.val.re ∨ sign (r i) ≠ sign (b i) :=
        or_iff_not_imp_left.mpr fun he hs => ho ⟨not_not.mp he, hs⟩
      exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [JordanMeasure.orbit_eq, hg i (re_sq (hz k i)) (sign_sq (r i)) hd, mul_zero]))
    exact hn.elim (· hi.1) (· hi.2)
  have eval (w : J → (I → Bool) → ℂ) :
      orbitalSum hz A w f = w j b * ∏ i, (A j i (b i)).scale := by
    rw [orbitalSum, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single b]
      · simp only [JordanMeasure.orbit_eq, hf, mul_one]
      · exact fun r _ hr => by rw [hzero j r (.inr hr), mul_zero]
      · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun r _ => by rw [hzero k r (.inl hk), mul_zero]
    · simp
  have h := congrFun he f
  rw [eval, eval] at h
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (A j i (b i)).scale_ne_zero) h

/-- Coefficients of the source orbit products for target weights `c` and local factors `K`. -/
def weights (K : I → ℂ) (c : J → ℂ) (j : J) (b : I → Bool) : ℂ :=
  c j * ∏ i, ((sign (b i) : ℂ) * K i / (A j i (b i)).scale)

theorem orbitalSum_weights (K : I → ℂ) (c : J → ℂ) (f : I → groupTests) :
    orbitalSum hz A (weights hz A K c) f =
      ∑ j, c j * ∏ i, (K i * signed (re_sq (hz j i)) (f i)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  let w (i : I) (b : Bool) := (sign b : ℂ) * K i / (A j i b).scale * (A j i b).orbit (f i)
  have hw (i : I) : K i * signed (re_sq (hz j i)) (f i) = ∑ b, w i b := by
    rw [Fintype.sum_bool, signed_orbits (hz j i) (A j i true) (A j i false)]
    simp only [w, sign, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  simp_rw [hw]
  rw [Fintype.prod_sum w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weights, mul_assoc, ← Finset.prod_mul_distrib]

variable [∀ i, Fact (¬ IsSquare (d i))] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (d i))) (L : I → ℂ) (t : I → ℝˣ)

/-- The product of actual regular orbital sums evaluated at a sampled tuple. -/
def regular (S : Set (Points d)) (f : I → groupTests) (r : S) : ℂ :=
  ∏ i, regularTransfer (μ i) (dt i) (f i).val AbsoluteValue.abs (L i) (t i) (-1) (r.val i)

def transfer (f : I → groupTests) : Tests d :=
  fun i => testTransfer (μ i) (dt i) (L i) (t i) (f i)

def factors (i : I) : ℂ := Cone.factor (μ i) (dt i) (L i) (t i)

theorem transfer_distribution (c : J → ℂ) (f : I → groupTests) :
    distribution z c (transfer μ dt L t f) = orbitalSum hz A (weights hz A (factors μ dt L t) c) f := by
  rw [orbitalSum_weights]
  refine Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ?_
  exact Finset.prod_congr rfl fun i _ => testTransfer_central (μ i) (dt i) (L i) (t i) (f i) (hz j i)

theorem orbital_iff (hinj : Function.Injective z) (S : Set (Points d))
    (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0) (p : J → (I → Bool) → ℂ) (c : J → ℂ) :
    Interpolates (pairedRows S (regular μ dt L t S)) (Sum.elim (orbitalSum hz A p) (distribution z c)) ↔
      p = weights hz A (factors μ dt L t) c ∧ ∀ j, c j ≠ 0 → z j ∈ closure S := by
  have hT (f : I → groupTests) : regular μ dt L t S f = samples S (transfer μ dt L t f) := by
    funext r
    exact Finset.prod_congr rfl fun i _ =>
      (testTransfer_regular (μ i) (dt i) (L i) (t i) (f i) (hS r.val r.property i)).symm
  rw [paired_iff S z c _ _ _ hinj hT]
  simp_rw [transfer_distribution hz A μ dt L t]
  exact and_congr_left' (funext_iff.symm.trans (orbitalSum_injective hz A hinj).eq_iff)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
