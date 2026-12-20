import Langlands.Endoscopy.Real.ProductRealCentre
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Reading the marked rows from an unordered real parameter -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix

namespace RealPlane

variable {k l : ℕ}

theorem angular_ker {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    gl (angular k) (RealWeil.ofComplex z) = 1 ↔ (z : ℂ) ^ k = 1 := by
  rw [← Units.val_inj, gl_complex, angular_star, Units.val_inv_eq_inv_val,
    angular_apply, hz, Complex.ofReal_one, div_one]
  constructor
  · intro h
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  · intro h
    rw [h, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem dvd_of_class_eq (hk : 0 < k)
    (h : realRow .orthogonal k = realRow .orthogonal l) : k ∣ l := by
  obtain ⟨g,hg⟩ := Quotient.exact h
  change ComplexGL 2 at g
  let ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  let z := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hn : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hk.ne'
  have he : g * gl (angular k) (RealWeil.ofComplex z) = gl (angular l) (RealWeil.ofComplex z) * g :=
    hg (RealWeil.ofComplex z)
  rw [(angular_ker hn).mpr hz.pow_eq_one, mul_one] at he
  apply (hz.pow_eq_one_iff_dvd l).mp
  apply (angular_ker hn).mp
  exact mul_right_cancel (he.symm.trans (one_mul g).symm)

theorem eq_of_class_eq (hk : 0 < k) (hl : 0 < l)
    (h : realRow .orthogonal k = realRow .orthogonal l) : k = l :=
  Nat.dvd_antisymm (dvd_of_class_eq hk h) (dvd_of_class_eq hl h.symm)

end RealPlane

theorem RealLine.eq_of_class_eq {ε δ : ℤˣ}
    (h : realRow (.line ε) 0 = realRow (.line δ) 0) : ε = δ := by
  have he : GeneralLinearGroup.det.comp (RealLine.gl ε) = GeneralLinearGroup.det.comp (RealLine.gl δ) :=
    congrArg determinantLClass h
  rw [RealLine.det, RealLine.det] at he
  have hj : ((ε : ℤ) : ℂ) = ((δ : ℤ) : ℂ) :=
    congrArg (fun f : RealWeil →* ℂˣ => (f RealWeil.j : ℂ)) he
  exact Units.ext (Int.cast_injective hj)

/-- One row with its trivial Arthur factor. -/
def realBlockOf (c : Kind) (k : ℕ) : Block RealLabels := ⟨c.rank, realRow c k, 1⟩

theorem realBlockOf_inj {c d : Kind} {k l : ℕ} (hk : c.Weight k) (hl : d.Weight l)
    (h : realBlockOf c k = realBlockOf d l) : c = d ∧ k = l := by
  have hr : c.rank = d.rank := congrArg Block.m h
  have hh : HEq (realRow c k) (realRow d l) := (Block.mk.inj h).2.1
  cases c <;> cases d <;> try exact False.elim ((by decide : (1 : ℕ+) ≠ 2) hr)
  all_goals try exact False.elim ((by decide : (2 : ℕ+) ≠ 1) hr)
  all_goals have h := eq_of_heq hh
  · exact ⟨congrArg Kind.line (RealLine.eq_of_class_eq h), Eq.trans hk (Eq.symm hl)⟩
  · exact ⟨rfl, RealPlane.eq_of_class_eq hk.1 hl.1 h⟩
  · have he := RealPlane.eq_of_class_eq hk.1 (Odd.pos hl) h
    exact (Nat.not_even_iff_odd.mpr hl (he ▸ hk.2)).elim
  · have he := RealPlane.eq_of_class_eq (Odd.pos hk) hl.1 h
    exact (Nat.not_even_iff_odd.mpr hk (he.symm ▸ hl.2)).elim
  · exact ⟨rfl, RealPlane.eq_of_class_eq (Odd.pos hk) (Odd.pos hl) h⟩

/-- Partial inverse on the set of prescribed blocks. -/
def readRow (b : Block RealLabels) : Option (Kind × ℕ) :=
  if h : ∃ p : Kind × ℕ, p.1.Weight p.2 ∧ realBlockOf p.1 p.2 = b then some h.choose else none

theorem readRow_eq {c : Kind} {k : ℕ} (h : c.Weight k) :
    readRow (realBlockOf c k) = some (c,k) := by
  unfold readRow
  split
  next he =>
    obtain ⟨hc,hk⟩ := realBlockOf_inj he.choose_spec.1 h he.choose_spec.2
    exact congrArg some (Prod.ext hc hk)
  next he => exact (he ⟨(c,k),h,rfl⟩).elim

variable {s : Shape} {D : RealData s} {x : RealSum} {k : s.I → ℕ}

theorem Discrete.read (hx : Discrete D x k) :
    x.map readRow = Finset.univ.val.map (fun i : s.I => some (s.kind i, k i)) := by
  rw [(weightModel_iff _ _ _).mp hx.weightModel, realSum, assemble, Multiset.map_map]
  exact congrArg (fun f : s.I → Option (Kind × ℕ) => Finset.univ.val.map f)
    (funext fun i => readRow_eq (hx.weights i))

theorem Discrete.eq_iff {s' : Shape} {D' : RealData s'} {y : RealSum} {l : s'.I → ℕ}
    (hx : Discrete D x k) (hy : Discrete D' y l) :
    x = y ↔ Finset.univ.val.map (fun i : s.I => (s.kind i, k i)) =
      Finset.univ.val.map (fun i : s'.I => (s'.kind i, l i)) := by
  constructor
  · intro h
    have he := hx.read.symm.trans ((congrArg (Multiset.map readRow) h).trans hy.read)
    have h' := congrArg (Multiset.map (fun p => p.getD (Kind.orthogonal, 0))) he
    rw [Multiset.map_map, Multiset.map_map] at h'
    exact h'
  · intro h
    have he := congrArg (Multiset.map (fun p : Kind × ℕ => realBlockOf p.1 p.2)) h
    rw [Multiset.map_map, Multiset.map_map] at he
    rw [(weightModel_iff _ _ _).mp hx.weightModel, (weightModel_iff _ _ _).mp hy.weightModel]
    exact he

theorem realSum_nodup_iff (hw : ∀ i, (s.kind i).Weight (k i)) :
    (realSum s k).Nodup ↔ Function.Injective fun i => (s.kind i, k i) := by
  change (Finset.univ.val.map (fun i : s.I => realBlockOf (s.kind i) (k i))).Nodup ↔ _
  rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  constructor
  · intro h i j he
    exact h i (Finset.mem_univ i) j (Finset.mem_univ j)
      (congrArg (fun p : Kind × ℕ => realBlockOf p.1 p.2) he)
  · intro h i _ j _ he
    obtain ⟨hc,hk⟩ := realBlockOf_inj (hw i) (hw j) he
    exact h (Prod.ext hc hk)

/-- Distinct plane weights leave only the possibility of repeated lines.
Those are already excluded by any discrete presentation of the same shape. -/
theorem Discrete.reweight (hx : Discrete D x k) (hs : DirectSumLStatement.{0})
    (hc : D.AcceptsStandard) {l : s.I → ℕ} {B : ℕ} (hw : ∀ i, (s.kind i).Weight (l i))
    (hsep : Separated s B l) : Discrete D (realSum s l) l := by
  have hx' := (weightModel_iff _ _ _).mp hx.weightModel
  have hd := (realSum_nodup_iff hx.weights).mp (hx' ▸ hx.distinct)
  have hnew : (realSum s l).Nodup := by
    apply (realSum_nodup_iff hw).mpr
    intro i j h
    have he : s.kind i = s.kind j := congrArg Prod.fst h
    have hl : l i = l j := congrArg Prod.snd h
    by_cases hi : s.rank i = 2
    · by_contra hij
      have hj : s.rank j = 2 := (congrArg Kind.rank he.symm).trans hi
      have hgap := hsep.2 i j hij hi hj
      omega
    · apply hd
      refine Prod.ext he ?_
      have hi' := hx.weights i
      have hj' := hx.weights j
      rw [← he] at hj'
      unfold Shape.rank at hi
      cases hkind : s.kind i <;> rw [hkind] at hi hi' hj'
      · exact Eq.trans hi' (Eq.symm hj')
      · exact (hi rfl).elim
      · exact (hi rfl).elim
  refine ⟨hx.series, hc l hx.series hw hnew (standardImage_realSum hs hw), generic_assemble _,
    ?_, hnew, hw, realSum_weightModel _ _⟩
  rw [← hx.degree_eq, hx']
  unfold degree realSum assemble
  rw [Multiset.map_map, Multiset.map_map]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization
