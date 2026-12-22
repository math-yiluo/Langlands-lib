import Langlands.Endoscopy.Real.ProductRealWeilTrace
import Langlands.Endoscopy.Real.ProductRealTorusLift

/-! # The sign lines and the character on the other Weil component -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix CM Cartan Cartan.TorusCocycle

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

/-- Sum of the values at `j` of the sign lines in the shape. -/
def Shape.lineTrace (s : Shape) : ℂ := ∑ i : Lines s, (((s.kind i.val).detSign : ℤ) : ℂ)

theorem Shape.eta_lines (s : Shape) : s.eta = (-1 : ℤˣ) ^ Fintype.card (Orthogonal s) *
    ∏ i : Lines s, (s.kind i.val).detSign := by
  have hp : (∏ i, if s.kind i = .orthogonal then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ Fintype.card (Orthogonal s) := by
    rw [← Finset.prod_filter, Finset.prod_const, Fintype.card_subtype]
  have hl : (∏ i, if s.kind i = .line (s.kind i).detSign then (s.kind i).detSign else 1) =
      ∏ i : Lines s, (s.kind i.val).detSign := by
    rw [← Finset.prod_filter]
    exact Finset.prod_subtype _ (by simp) (fun i => (s.kind i).detSign)
  rw [Shape.eta, ← hp, ← hl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s.kind i <;> simp [Kind.detSign]

private theorem sign_injective (hx : Discrete D x k) :
    Function.Injective (fun i : Lines s => (s.kind i.val).detSign) := by
  have he := (weightModel_iff _ _ _).mp hx.weightModel
  have hinj := (realSum_nodup_iff hx.weights).mp (he ▸ hx.distinct)
  have hzero (i : Lines s) : k i.val = 0 := by
    have hw := hx.weights i.val
    rw [i.property] at hw
    exact hw
  intro i j h
  apply Subtype.ext
  apply hinj
  exact Prod.ext (i.property.trans ((congrArg Kind.line h).trans j.property.symm))
    ((hzero i).trans (hzero j).symm)

theorem Discrete.lineTrace_even (hx : Discrete D x k) (he : Even s.NO) : s.lineTrace = 0 := by
  have h := hx.lines_le_two
  have hc := Cartan.count s
  have hp := Nat.even_iff.mp he
  rcases (show Fintype.card (Lines s) = 0 ∨ Fintype.card (Lines s) = 2 by omega) with hz | ht
  · let _ := Fintype.card_eq_zero_iff.mp hz
    simp [Shape.lineTrace]
  · let e := (Fintype.equivFinOfCardEq ht).symm
    have hd := (sign_injective hx).ne (e.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    unfold Shape.lineTrace
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    change (s.kind (e 0).val).detSign ≠ (s.kind (e 1).val).detSign at hd
    rcases Int.units_eq_one_or (s.kind (e 0).val).detSign with h₀|h₀ <;>
      rcases Int.units_eq_one_or (s.kind (e 1).val).detSign with h₁|h₁ <;> simp_all

theorem Discrete.lineTrace_odd (hx : Discrete D x k) (ho : Odd s.NO) :
    s.lineTrace = (((s.eta * pairSign s : ℤˣ) : ℤ) : ℂ) := by
  have h := hx.lines_le_two
  have hc := Cartan.count s
  have hp := Nat.odd_iff.mp ho
  have ht : Fintype.card (Lines s) = 1 := by omega
  have hr : Fintype.card (Orthogonal s) = s.NO / 2 := by omega
  let e := (Fintype.equivFinOfCardEq ht).symm
  have hsign : pairSign s * pairSign s = 1 := by
    rcases Int.units_eq_one_or (pairSign s) with he|he <;> simp [he]
  rw [Shape.lineTrace, Shape.eta_lines, hr, ← Equiv.sum_comp e, ← Equiv.prod_comp e,
    Fin.sum_univ_one, Fin.prod_univ_one]
  change _ = (((pairSign s * _ * pairSign s : ℤˣ) : ℤ) : ℂ)
  rw [mul_right_comm, hsign, one_mul]

private theorem row_odd (a : Kind) (l : ℕ) (w : RealWeil) (hw : w.parity = true) :
    weilTrace (rowRep a l) w =
      if a = .line a.detSign then ((a.detSign : ℤ) : ℂ) else 0 := by
  have hp : weilTrace (RealPlane.parameter (RealPlane.angular l)) w = 0 := by
    change trace (RealPlane.gl (RealPlane.angular l) w).val = _
    rw [RealPlane.gl_odd _ _ hw, trace_fin_two_of, zero_add]
  cases a with
  | line ε =>
    change trace (RealLine.gl ε w).val = _
    rw [trace_fin_one]
    change (RealLine.sign ε w : ℂ) = _
    simp [RealLine.sign_apply, hw, Kind.detSign]
  | orthogonal => exact hp
  | symplectic => exact hp

theorem Discrete.trace_odd (hx : Discrete D x k) (w : RealWeil) (hw : w.parity = true) :
    sumWeilTrace x w = s.lineTrace := by
  let ρ := fun i : s.I => rowRep (s.kind i) (k i)
  have he : realRows s k = fun i => lClassOf (ρ i) := funext fun i => (rowRep_class _ _).symm
  rw [(weightModel_iff _ _ _).mp hx.weightModel, realSum, he, sumWeilTrace_representatives]
  simp only [ρ, row_odd _ _ w hw]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun i => (((s.kind i).detSign : ℤ) : ℂ))

theorem AngularFactors.trace_odd (hf : AngularFactors s x α β) (hx : Discrete D x k)
    (w : RealWeil) (hw : w.parity = true) :
    weilTrace β w = (↑(s.NO % 2) : ℂ) * (RealLine.sign (pairSign s) w : ℂ) := by
  have hp := hf.project w
  have hv : (minusOne * w).parity = true := by rw [RealWeil.parity_mul, hw]; rfl
  rw [hx.trace_odd w hw, hx.trace_odd _ hv] at hp
  rcases Nat.even_or_odd s.NO with he | ho
  · rw [hx.lineTrace_even he, Nat.even_iff.mp he, pow_zero, one_mul] at hp
    rw [← hp, Nat.even_iff.mp he]; norm_num
  · rw [hx.lineTrace_odd ho, Nat.odd_iff.mp ho, pow_one] at hp
    apply mul_left_cancel₀ (realMark s.eta w).ne_zero
    rw [← hp, Nat.odd_iff.mp ho]
    change _ = (RealLine.sign s.eta w : ℂ) * _
    simp [RealLine.sign_apply, hw]

end Langlands.Endoscopy.Real.ProductGlobalization
