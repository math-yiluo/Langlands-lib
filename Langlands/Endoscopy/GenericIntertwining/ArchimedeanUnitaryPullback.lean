import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCPullback
import Langlands.Endoscopy.Classical.TitsUnitaryRangeProof
import Langlands.Endoscopy.PinnedTwist

/-! # Pinned change of unitary Levi

The interval argument of `TitsUnitaryActionProof` is used here with the complex
Tits lift and the archimedean Levi chart.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.ClassicalTits.Unitary.ArchChart

open EvenOrthogonal (Cuts)
open SplitBC (Family size Index blockPos middlePos)
open SplitBC.LeviBlocks
open NormalizedIntertwining GenericIntertwining GenericIntertwining.ClassicalForm
open SelfDualBlocks (monomial monomial_apply)
open scoped _root_.Matrix

/-- The real points of the residual unitary group in the chosen parity. -/
abbrev residual (b : Family) (k : ℕ) := QuasiSplitUnitary.groupOf Complex.conjAe (size b k)

variable {n : ℕ} {b : Family} {c d : Cuts n} {B : BlockMap c d} {a : Signed (size b n)}

/-! ### Preimages of the initial blocks and of the middle -/

private theorem perm_block (h : Corresponds b B a) (k : d.ends) (i : Fin (c.width (B.perm k))) :
    a.perm (blockPos b c (B.perm k) i) =
      if B.sign k = 0 then blockPos b d k (i.cast (B.size k))
      else (blockPos b d k (i.cast (B.size k)).rev).rev := by
  obtain ⟨u, hu, ha⟩ := h
  let x : Fin n := ⟨(blockPos b c (B.perm k) i).val,
    (blockPos_lt_last c _ _).trans_le (SplitBC.last_le c)⟩
  have hx : x.val = c.start (B.perm k) + i.val := rfl
  obtain ⟨hp, hf⟩ := hu.2.1 k x (by omega) (blockPos_lt_end (b := b) c _ _)
  rw [BlockMap.position, hx, Nat.add_sub_cancel_left] at hp
  change a.perm (SplitBC.row b x) = _
  rw [ha.2.2]
  by_cases hs : B.sign k = 0
  · simp only [hs, ne_eq, not_true_eq_false, iff_false, Bool.not_eq_true] at hf
    simp only [hs, hf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    exact Fin.ext hp
  · simp only [hs, ↓reduceIte, hf.mpr hs] at hp ⊢
    apply congrArg Fin.rev
    apply Fin.ext
    change (u.perm x).val = _
    rw [hp, blockPos_val, Fin.val_rev, Fin.val_cast]
    have := width_eq d k
    have := B.size k
    omega

private theorem preimage_left (h : Corresponds b B a) {k : d.ends} (hs : B.sign k = 0)
    (i : Fin (d.width k)) : a.perm.symm (blockPos b d k i) =
      blockPos b c (B.perm k) (i.cast (B.size k).symm) := by
  apply a.perm.injective
  simp [perm_block h, hs]

private theorem preimage_right (h : Corresponds b B a) {k : d.ends} (hs : B.sign k ≠ 0)
    (i : Fin (d.width k)) : a.perm.symm (blockPos b d k i) =
      (blockPos b c (B.perm k) (i.rev.cast (B.size k).symm)).rev := by
  have hr := h.choose_spec.2.2.1
  apply a.perm.injective
  rw [Equiv.apply_symm_apply, hr, perm_block h]
  simp [hs]

private theorem fixed_middle (h : Corresponds b B a) (x : Index b n)
    (hx : c.last ≤ x.val) (hr : c.last ≤ x.rev.val) : a.perm x = x := by
  obtain ⟨u, hu, ha⟩ := h
  have init (y : Index b n) (hy : c.last ≤ y.val) (hlt : y.val < n) : a.perm y = y := by
    let i : Fin n := ⟨y.val, hlt⟩
    obtain ⟨hp, hf⟩ := hu.2.2 i hy
    change a.perm (SplitBC.row b i) = SplitBC.row b i
    rw [ha.2.2, hp, hf, ite_eq_right Bool.false_ne_true]
  by_cases hl : x.val < n
  · exact init x hx hl
  by_cases hl' : x.rev.val < n
  · apply Fin.rev_injective
    rw [← ha.2.1, init x.rev hr hl']
  have eq : x.rev = x := by
    apply Fin.ext
    rw [Fin.val_rev] at hl' ⊢
    have := x.isLt
    cases b <;> simp only [size] at * <;> omega
  have he := ha.2.1 x
  rw [eq] at he
  have he' := congrArg Fin.val he
  have hx' := congrArg Fin.val eq
  apply Fin.ext
  rw [Fin.val_rev] at he' hx'
  omega

private theorem preimage_middle (h : Corresponds b B a) (e : c.last = d.last)
    (i : Index b (n - d.last)) : a.perm.symm (middlePos b d i) =
      middlePos b c (i.cast (congrArg (fun r => size b (n - r)) e.symm)) := by
  have hs := size_eq b (SplitBC.last_le d)
  have hi := i.isLt
  have hx : a.perm (middlePos b d i) = middlePos b d i :=
    fixed_middle h _ (by rw [middlePos_val]; omega) (by rw [Fin.val_rev, middlePos_val]; omega)
  refine (a.perm.symm_apply_eq.mpr hx.symm).trans ?_
  apply Fin.ext
  rw [middlePos_val, middlePos_val, Fin.val_cast]
  exact congrArg (· + i.val) e.symm

private theorem exponents {r l : ℕ} (w : Equiv.Perm (Fin r)) (g : Fin l → Fin r) (s t : ℕ)
    (hs : ∀ i, (w.symm (g i)).val = s + i.val) (ht : ∀ i, (g i).val = t + i.val)
    (i j : Fin l) : titsExponent w (w.symm (g i)) = titsExponent w (w.symm (g j)) := by
  have inv (k : Fin r) (u : Fin l) :
      (w.symm (g u) < k ∧ w k < g u) ↔ s + l ≤ k.val ∧ (w k).val < t := by
    have hu := hs u
    have hu' := ht u
    constructor
    · rintro ⟨hk, hk'⟩
      constructor
      · by_contra! hlt
        let v : Fin l := ⟨k.val - s, by omega⟩
        have hv : v.val = k.val - s := rfl
        have he : w.symm (g v) = k := Fin.ext (by have := hs v; omega)
        have hh := congrArg Fin.val (w.symm_apply_eq.mp he)
        rw [ht] at hh
        omega
      · by_contra! hge
        let v : Fin l := ⟨(w k).val - t, by omega⟩
        have hv : v.val = (w k).val - t := rfl
        have he : g v = w k := Fin.ext (by have := ht v; omega)
        have hh := hs v
        rw [he, Equiv.symm_apply_apply] at hh
        omega
    · omega
  unfold titsExponent
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, inv]

private theorem reflected_val (k : d.ends) (i : Fin (d.width k)) :
    (blockPos b c (B.perm k) (i.rev.cast (B.size k).symm)).rev.val =
      size b n - (B.perm k).val + i.val := by
  have := (c.bounds (B.perm k) (B.perm k).property).2
  have := SplitBC.two_mul_le_size b n
  have := width_eq c (B.perm k)
  have := B.size k
  rw [Fin.val_rev, blockPos_val, Fin.val_cast, Fin.val_rev]
  omega

private theorem interval_entry {r l : ℕ} (w : Equiv.Perm (Fin r)) (g : Fin l → Fin r) (s t : ℕ)
    (hs : ∀ i, (w.symm (g i)).val = s + i.val) (ht : ∀ i, (g i).val = t + i.val)
    (m : GeneralLinear r ℂ) (i j : Fin l) :
    (NormalizedIntertwining.Archimedean.titsLift ℂ w * m * (NormalizedIntertwining.Archimedean.titsLift ℂ w)⁻¹) (g i) (g j) = m (w.symm (g i)) (w.symm (g j)) := by
  let T := NormalizedIntertwining.Archimedean.titsLift ℂ w
  let Y := T * m * T⁻¹
  have he : Y.val * T.val = T.val * m.val := congrArg Units.val (inv_mul_cancel_right (T * m) T)
  have hm := congrArg (fun X : Matrix (Fin r) (Fin r) ℂ => X (g i) (w.symm (g j))) he
  have hd : linearSigns ℂ w (w.symm (g i)) = linearSigns ℂ w (w.symm (g j)) := by
    unfold linearSigns
    rw [exponents w g s t hs ht i j]
  change (Y.val * T.val) (g i) (w.symm (g j)) = (T.val * m.val) (g i) (w.symm (g j)) at hm
  have ht' : T = monomial w (linearSigns ℂ w) := linearTits_eq _ _
  rw [ht'] at hm
  simp only [Matrix.mul_apply, monomial_apply, Equiv.apply_symm_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Equiv.symm_apply_eq, hd] at hm
  exact mul_right_cancel₀ (linearSigns ℂ w (w.symm (g j))).ne_zero (hm.trans (mul_comm _ _))

open QuasiSplitUnitary.Levi (productEquiv insertBlocks insertBlocks_left insertBlocks_right
  insertBlocks_middle)
open Tempered.SplitBCSignedLift (cast_apply cast_inv)

private theorem initial_entry (h : Corresponds b B a) (x : c.Blocks ℂ)
    (y : residual b (n - c.last)) (k : d.ends) (i j : Fin (d.width k)) :
    let m := insertBlocks (Complex.conjAe) (Langlands.Endoscopy.Real.conjAe_mul_self) b c (x, y.val)
    (NormalizedIntertwining.Archimedean.titsLift ℂ a.perm * m * (NormalizedIntertwining.Archimedean.titsLift ℂ a.perm)⁻¹) (blockPos b d k i) (blockPos b d k j) =
      B.act (Complex.conjAe) (Langlands.Endoscopy.Real.conjAe_mul_self) x k i j := by
  dsimp only
  by_cases hs : B.sign k = 0
  · have he (l : Fin (d.width k)) : (a.perm.symm (blockPos b d k l)).val =
        c.start (B.perm k) + l.val := by rw [preimage_left h hs, blockPos_val, Fin.val_cast]
    rw [interval_entry _ _ _ _ he (blockPos_val d k), preimage_left h hs, preimage_left h hs,
      insertBlocks_left, BlockMap.act, Tempered.flipBy, ite_eq_left hs, BlockMap.read,
      cast_apply (B.size k)]
  · have he (l : Fin (d.width k)) : (a.perm.symm (blockPos b d k l)).val =
        size b n - (B.perm k).val + l.val := by rw [preimage_right h hs, reflected_val]
    rw [interval_entry _ _ _ _ he (blockPos_val d k), preimage_right h hs, preimage_right h hs,
      insertBlocks_right, reflected_val, reflected_val, pow_add, pow_add,
      mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      BlockMap.act, Tempered.flipBy, ite_eq_right hs, glTwist_entry, BlockMap.read,
      cast_inv (B.size k), cast_apply (B.size k)]

private theorem middle_cast {l t : ℕ} (e : l = t) (y : residual b (n - l))
    (i j : Index b (n - t)) :
    (cast (congrArg (fun r => ↥(residual b (n - r))) e) y).val i j =
      y.val (i.cast (congrArg (fun r => size b (n - r)) e.symm))
        (j.cast (congrArg (fun r => size b (n - r)) e.symm)) := by
  subst t
  rfl

private theorem middle_entry (h : Corresponds b B a) (e : c.last = d.last)
    (x : c.Blocks ℂ) (y : residual b (n - c.last)) (i j : Index b (n - d.last)) :
    let m := insertBlocks (Complex.conjAe) (Langlands.Endoscopy.Real.conjAe_mul_self) b c (x, y.val)
    (NormalizedIntertwining.Archimedean.titsLift ℂ a.perm * m * (NormalizedIntertwining.Archimedean.titsLift ℂ a.perm)⁻¹) (middlePos b d i) (middlePos b d j) =
      (cast (congrArg (fun r => ↥(residual b (n - r))) e) y).val i j := by
  have he (l : Index b (n - d.last)) : (a.perm.symm (middlePos b d l)).val = c.last + l.val := by
    rw [preimage_middle h e, middlePos_val, Fin.val_cast]
  dsimp only
  rw [interval_entry _ _ _ _ he (middlePos_val d), preimage_middle h e, preimage_middle h e,
    insertBlocks_middle, middle_cast e]


/-- Conjugation by the complex Tits lift on the actual unitary matrices. -/
theorem conjugates (h : Corresponds b B a) (x : c.Blocks ℂ) (y : residual b (n - c.last)) :
    let e := h.choose_spec.1.1
    let w := unitaryStandardLift ((rangeStatement b n c d).2.2 B a h)
    w.rep * (unitaryLeviEquiv b c (x,y)).val * w.rep⁻¹ =
      (unitaryLeviEquiv b d (B.act Complex.conjAe Langlands.Endoscopy.Real.conjAe_mul_self x,
        cast (congrArg (fun s => ↥(residual b (n - s))) e) y)).val := by
  intro e w
  let X := unitaryLeviEquiv b c (x,y)
  have ha := (rangeStatement b n c d).2.2 B a h
  have ht := unitaryTits_based (SplitBC.cutLabel_isSelfDual (b := b) c)
    (SplitBC.cutLabel_isSelfDual (b := b) d) (relative_rev ha)
    ⟨relative_labels ha, Transporter.relative_order ha⟩
  let q : (unitaryStandard b d).pair.leviSubgroup :=
    ⟨w.rep * X.val * w.rep⁻¹, (ht.1 X.val).mpr X.property⟩
  suffices hq : q = unitaryLeviEquiv b d
      (B.act Complex.conjAe Langlands.Endoscopy.Real.conjAe_mul_self x,
        cast (congrArg (fun s => ↥(residual b (n - s))) e) y) from congrArg Subtype.val hq
  apply (unitaryLeviEquiv b d).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  · exact initial_entry h x y k i j
  · exact middle_entry h e x y i j

end Langlands.Endoscopy.ClassicalTits.Unitary.ArchChart

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open ClassicalTits SplitBC SmoothModel
open EvenOrthogonal (Cuts)
open ClassicalTits.Unitary (level Corresponds rangeStatement)
open ClassicalTits.Unitary.ArchChart (residual)

variable {n : ℕ} {b : Family} {c d : Cuts n} {B : BlockMap c d} {a : Signed (size b n)}

theorem unitaryTits_pullsBack (ha : Corresponds b B a) :
    PinnedBlocks.PullsBack B (unitaryLeviEquiv b c) (unitaryLeviEquiv b d)
      Complex.conjAe Langlands.Endoscopy.Real.conjAe_mul_self
      (rankPullback (fun k => residual b k) (congrArg (n - ·) ha.choose_spec.1.1))
      (unitaryStandardLift ((rangeStatement b n c d).2.2 B a ha)).leviConjugation := by
  intro x r
  apply Subtype.ext
  let e := ha.choose_spec.1.1
  let w := unitaryStandardLift ((rangeStatement b n c d).2.2 B a ha)
  let y := rankPullback (fun k => residual b k) (congrArg (n - ·) e) r
  have he := ClassicalTits.Unitary.ArchChart.conjugates ha x y
  have hr := PinnedBlocks.cast_rankPullback (fun k => residual b k) e n r
  dsimp only at he
  rw [show cast (congrArg (fun s => ↥(residual b (n-s))) e) y = r from hr] at he
  change w.rep⁻¹ * _ * w.rep = _
  rw [← he, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

theorem unitaryTits_exists_pullsBack (h : (level b c).Relative (level b d) a) :
    ∃ (B : BlockMap c d) (ha : Corresponds b B a),
      PinnedBlocks.PullsBack B (unitaryLeviEquiv b c) (unitaryLeviEquiv b d)
        Complex.conjAe Langlands.Endoscopy.Real.conjAe_mul_self
        (rankPullback (fun k => residual b k) (congrArg (n - ·) ha.choose_spec.1.1))
        (unitaryStandardLift h).leviConjugation := by
  obtain ⟨B, ha, _⟩ := (rangeStatement b n c d).1 a h
  exact ⟨B, ha, unitaryTits_pullsBack ha⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
