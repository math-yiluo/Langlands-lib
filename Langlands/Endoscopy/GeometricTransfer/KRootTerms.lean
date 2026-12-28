import Langlands.Endoscopy.GeometricTransfer.RealCuspExtension
import Langlands.Endoscopy.GeometricTransfer.KSignBoundary
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

/-! # Angular χ-data and elliptic root factors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealRoot
open SimultaneousTransfer Complex
open scoped Classical Topology Real
open Filter

/-- The angular character of the complex root field. -/
def angular : ℂˣ →* ℂˣ := Circle.toUnits.comp RealPhase.phase

theorem angular_apply (z : ℂˣ) : (angular z : ℂ) = phase (z : ℂ) := rfl

theorem angular_inverse (z : ℂˣ) : (angular z : ℂ)⁻¹ = phase (z.val⁻¹) := by
  rw [← Units.val_inv_eq_inv_val, ← map_inv, angular_apply, Units.val_inv_eq_inv_val]

namespace Root
variable (r : Root)

/-- Both norm-root values are nonzero. -/
def Valid : Prop := r.u ≠ 0 ∧ r.s ≠ 0

/-- Regularity in the source for the indivisible restricted root and, in
 type two, the doubled restricted root. -/
def Regular (x : ℝ) : Prop := value r.u r.n x ≠ 1 ∧ (r.kind = .two → value r.u r.n x ≠ -1)

theorem avoids {r : Root} {x : ℝ} (h : r.Regular x) (hw : r.wall) : x ≠ 0 := by
  intro hx
  subst x
  simp only [Regular, ofReal_zero, value_zero] at h
  exact hw.elim h.1 fun e => h.2 e.1 e.2

private theorem value_hit (u a : ℂ) (ha : a ≠ 0) (n : ℝ) (hn : 0 < n) :
    ∀ᶠ x : ℝ in 𝓝 0, value u n x = a → u = a ∧ x = 0 := by
  by_cases h : u = a
  · subst u
    let f (x : ℝ) := -I * (n : ℂ) * x
    have hc : ContinuousAt (fun x => (f x).im) 0 := by unfold f; fun_prop
    have hg : -π < (f 0).im := by simp [f, Real.pi_pos]
    have hl : (f 0).im < π := by simp [f, Real.pi_pos]
    filter_upwards [hc.eventually (lt_mem_nhds hg), hc.eventually (gt_mem_nhds hl)] with x hx hy he
    have he' : Complex.exp (f x) = 1 := mul_left_cancel₀ ha (he.trans (mul_one _).symm)
    have hf := Complex.log_exp (x := f x) hx (le_of_lt hy)
    rw [he', Complex.log_one] at hf
    have hnx : -I * (n : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hn.ne')
    exact ⟨rfl, ofReal_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hnx)⟩
  · have hc : ContinuousAt (fun x : ℝ => value u n x) 0 := by unfold value; fun_prop
    filter_upwards [hc.eventually_ne (show value u n (0 : ℝ) ≠ a by simpa)] with x hx he
    exact (hx he).elim

/-- Near the origin the only exclusions are precisely the base walls. -/
theorem regular_iff : ∀ᶠ x : ℝ in 𝓝 0, r.Regular x ↔ (r.wall → x ≠ 0) := by
  have hn : 0 < (r.n : ℝ) := by exact_mod_cast r.pos
  filter_upwards [value_hit r.u 1 one_ne_zero _ hn,
    value_hit r.u (-1) (neg_ne_zero.mpr one_ne_zero) _ hn] with x h k
  exact ⟨avoids, fun hx => ⟨fun e => hx (.inl (h e).1) (h e).2,
    fun ht e => hx (.inr ⟨ht, (k e).1⟩) (k e).2⟩⟩

def second : Bool := match r.kind with
  | .one => false
  | .two => true

def normUnit (h : r.Valid) (x : ℝ) : ℂˣ :=
  Units.mk0 (value r.u r.n x) (mul_ne_zero h.1 (exp_ne_zero _))

def dualUnit (h : r.Valid) : ℂˣ := Units.mk0 r.s h.2

private def aData : ℂˣ := Units.mk0 I I_ne_zero

private theorem dual_eq_one (h : r.Valid) : r.dualUnit h = 1 ↔ r.s = 1 :=
  ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩

private theorem dual_eq_neg (h : r.Valid) : r.dualUnit h = -1 ↔ r.s = -1 :=
  ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩

private theorem argument_ne (h : r.Valid) (x : ℝ) (hx : r.Regular x) :
    rootArgument r.second (r.dualUnit h) (r.normUnit h x) aData ≠ 0 := by
  unfold rootArgument
  split
  · exact one_ne_zero
  split
  · have ht : r.kind = .two := by
      rename_i ht
      cases hk : r.kind <;> simp_all only [second, Bool.false_eq_true]
    split
    · exact fun he => hx.2 ht (add_eq_zero_iff_eq_neg.mp he)
    · apply div_ne_zero _ I_ne_zero
      apply sub_ne_zero.mpr
      intro he
      exact (sq_eq_one_iff.mp he).elim hx.1 (hx.2 ht)
  · exact div_ne_zero (sub_ne_zero.mpr hx.1) I_ne_zero

/-- The orbit representative with complex root field, $a=i$ and angular character. -/
def orbitTerm (h : r.Valid) (x : ℝ) (hx : r.Regular x) : RootTerm ℝ where
  K := ℂ
  typeTwo := r.second
  dualNorm := r.dualUnit h
  norm := r.normUnit h x
  a := aData
  χ := angular
  nonzero := r.argument_ne h x hx

theorem inverse_orbitTerm (h : r.Valid) (x : ℝ) (hx : r.Regular x) :
    ((r.orbitTerm h x hx).value : ℂ)⁻¹ = r.inverseII x := by
  change (angular (Units.mk0 _ (r.argument_ne h x hx)) : ℂ)⁻¹ = _
  rw [angular_inverse, Units.val_mk0, rootArgument, inverseII]
  simp only [dual_eq_one, dual_eq_neg, normUnit, Units.val_mk0, aData]
  by_cases hs : r.s = 1
  · simp [hs, phase]
  rw [ite_eq_right hs, ite_eq_right hs]
  cases hk : r.kind with
  | one => simp [second, hk, div_eq_mul_inv]; rfl
  | two =>
    by_cases hn : r.s = -1 <;> simp [hn, second, hk, div_eq_mul_inv] <;> rfl

end Root

namespace Branch
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Branch.{u,v} E)

def Valid : Prop := ∀ i, (b.root i).Valid

def Regular (x : E) : Prop := ∀ i, (b.root i).Regular (b.coord i x)

theorem regular_iff : ∀ᶠ x in 𝓝 (0 : E), b.Regular x ↔
    (∀ i, (b.root i).wall → b.coord i x ≠ 0) := by
  have h (i : Fin b.count) : ∀ᶠ x in 𝓝 (0 : E),
      (b.root i).Regular (b.coord i x) ↔ ((b.root i).wall → b.coord i x ≠ 0) := by
    have ht : Tendsto (b.coord i) (𝓝 0) (𝓝 0) := by
      simpa using (b.coord i).continuous.tendsto 0
    exact ht.eventually (b.root i).regular_iff
  filter_upwards [eventually_all.mpr h] with x hx
  exact forall_congr' hx

def product (h : b.Valid) (x : E) (hx : b.Regular x) : RootProduct ℝ where
  Orbit := Fin b.count
  term i := (b.root i).orbitTerm (h i) (b.coord i x) (hx i)

theorem inverse_product (h : b.Valid) (x : E) (hx : b.Regular x) :
    ((b.product h x hx).deltaII : ℂ)⁻¹ = ∏ i, (b.root i).inverseII (b.coord i x) := by
  change ((∏ i, ((b.root i).orbitTerm (h i) (b.coord i x) (hx i)).value : ℂˣ) : ℂ)⁻¹ = _
  rw [Units.coe_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => (b.root i).inverse_orbitTerm (h i) _ _

end Branch
end Langlands.Endoscopy.GeometricTransfer.RealRoot
