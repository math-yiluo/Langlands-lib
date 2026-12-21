import Langlands.Endoscopy.Classical.TitsUnitaryAction
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.UnitaryLevi
import Langlands.Endoscopy.Tempered.SplitBCSignedLiftProof

/-! # Conjugation on the standard unitary Levi product -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open SplitBC (Family size Index cutLabel cutLabel_isSelfDual blockPos middlePos)
open SplitBC.LeviBlocks
open QuasiSplitUnitary (points standardParabolic conjugation conjugation_sq mem_levi)
open NormalizedIntertwining GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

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

/-! ### Transport of the partition into blocks -/

private theorem fiber_block (c : Cuts n) (k : c.ends) (i : Fin (c.width k)) (x : Index b n) :
    cutLabel b c x = cutLabel b c (blockPos b c k i) ↔ ∃ j, blockPos b c k j = x := by
  rw [cutLabel_blockPos]
  exact ⟨exists_blockPos_of_cutLabel c, by rintro ⟨j, rfl⟩; exact cutLabel_blockPos c k j⟩

private theorem fiber_middle (c : Cuts n) (i : Index b (n - c.last)) (x : Index b n) :
    cutLabel b c x = cutLabel b c (middlePos b c i) ↔ ∃ j, middlePos b c j = x := by
  rw [cutLabel_middlePos]
  exact ⟨exists_middlePos_of_cutLabel c, by rintro ⟨j, rfl⟩; exact cutLabel_middlePos c j⟩

private theorem fiber_transport {s t : ℕ} (e : Fin t ≃ Fin s)
    (f : Fin s → Index b n) (g : Fin t → Index b n)
    (hf : ∀ i x, cutLabel b c x = cutLabel b c (f i) ↔ ∃ j, f j = x)
    (hg : ∀ i x, cutLabel b d x = cutLabel b d (g i) ↔ ∃ j, g j = x)
    (he : ∀ i, a.perm.symm (g i) = f (e i)) (i : Fin t) (x : Index b n) :
    cutLabel b c (a.perm.symm x) = cutLabel b c (a.perm.symm (g i)) ↔
      cutLabel b d x = cutLabel b d (g i) := by
  rw [he, hf, hg]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨l, rfl⟩ := e.surjective j
    exact ⟨l, a.perm.symm.injective ((he l).trans hj)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨e j, (he j).symm⟩

private theorem fiber_left (h : Corresponds b B a) (k : d.ends) (i : Fin (d.width k))
    (x : Index b n) :
    cutLabel b c (a.perm.symm x) = cutLabel b c (a.perm.symm (blockPos b d k i)) ↔
      cutLabel b d x = cutLabel b d (blockPos b d k i) := by
  by_cases hs : B.sign k = 0
  · exact fiber_transport (finCongr (B.size k).symm) _ _ (fiber_block c (B.perm k))
      (fiber_block d k) (preimage_left h hs) i x
  · refine fiber_transport (Fin.revPerm.trans (finCongr (B.size k).symm))
      (fun j => (blockPos b c (B.perm k) j).rev) _ ?_ (fiber_block d k) (preimage_right h hs) i x
    intro j y
    rw [← show cutLabel b c y.rev = cutLabel b c (blockPos b c (B.perm k) j) ↔
          cutLabel b c y = cutLabel b c (blockPos b c (B.perm k) j).rev by
            rw [cutLabel_isSelfDual c, cutLabel_isSelfDual c, neg_eq_iff_eq_neg], fiber_block]
    exact exists_congr fun l => Fin.rev_eq_iff.symm

private theorem labels (h : Corresponds b B a) (x y : Index b n) :
    cutLabel b c (a.perm.symm x) = cutLabel b c (a.perm.symm y) ↔ cutLabel b d x = cutLabel b d y := by
  obtain ⟨z, rfl⟩ := cellPos_surjective d y
  rcases z with ⟨k, i⟩ | i | ⟨k, i⟩
  · exact fiber_left h k i x
  · have e := h.choose_spec.1.1
    exact fiber_transport (finCongr (congrArg (fun r => size b (n - r)) e.symm)) _ _
      (fiber_middle c) (fiber_middle d) (preimage_middle h e) i x
  · have hr (z : Index b n) : a.perm.symm z.rev = (a.perm.symm z).rev := by
      apply a.perm.injective
      rw [h.choose_spec.2.2.1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have ht := fiber_left h k i x.rev
    rw [hr, cutLabel_isSelfDual c, cutLabel_isSelfDual d, neg_eq_iff_eq_neg,
      neg_eq_iff_eq_neg] at ht
    simp only [cellPos]
    rw [hr, cutLabel_isSelfDual c, cutLabel_isSelfDual d]
    exact ht

/-! ### Signs of a translated interval -/

/-- On two intervals identified in increasing order the same indices contribute
an inversion at each source position. -/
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

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

private theorem interval_entry {r l : ℕ} (w : Equiv.Perm (Fin r)) (g : Fin l → Fin r) (s t : ℕ)
    (hs : ∀ i, (w.symm (g i)).val = s + i.val) (ht : ∀ i, (g i).val = t + i.val)
    (m : GeneralLinear r E.Carrier) (i j : Fin l) :
    (titsLift E w * m * (titsLift E w)⁻¹) (g i) (g j) = m (w.symm (g i)) (w.symm (g j)) := by
  have he := titsLift_conj_entry (F := E) w m (w.symm (g i)) (w.symm (g j))
  have hd : titsDiagonalEntry E w (w.symm (g i)) = titsDiagonalEntry E w (w.symm (g j)) := by
    unfold titsDiagonalEntry
    rw [exponents w g s t hs ht i j]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hd,
    mul_comm (titsDiagonalEntry E w _), mul_assoc _ (titsDiagonalEntry E w _),
    titsDiagonalEntry_mul_self, mul_one] at he
  exact he

/-! ### Conjugation on the actual Levi -/

private theorem carries (h : Corresponds b B a) (g : points F E b n) :
    let w : points F E b n := ⟨titsLift E a.perm, lift_mem F E _ h.choose_spec.2.2.1⟩
    g ∈ (standardParabolic F E b c).M ↔ w * g * w⁻¹ ∈ (standardParabolic F E b d).M := by
  dsimp only
  rw [mem_levi, mem_levi]
  have hz (i j : Index b n) :
      (titsLift E a.perm * g.val * (titsLift E a.perm)⁻¹) i j = 0 ↔
        g.val (a.perm.symm i) (a.perm.symm j) = 0 := by
    have he := titsLift_conj_entry (F := E) a.perm g.val (a.perm.symm i) (a.perm.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    simp [he, titsDiagonalEntry]
  constructor
  · intro hg i j hij
    exact (hz i j).mpr (hg _ _ (mt (labels h i j).mp hij))
  · intro hg x y hxy
    obtain ⟨i, rfl⟩ := a.perm.symm.surjective x
    obtain ⟨j, rfl⟩ := a.perm.symm.surjective y
    exact (hz i j).mp (hg i j (mt (labels h i j).mpr hxy))

open QuasiSplitUnitary.Levi (productEquiv insertBlocks insertBlocks_left insertBlocks_right
  insertBlocks_middle)
open Tempered.SplitBCSignedLift (cast_apply cast_inv)

private theorem initial_entry (h : Corresponds b B a) (x : c.Blocks E.Carrier)
    (y : points F E b (n - c.last)) (k : d.ends) (i j : Fin (d.width k)) :
    let m := insertBlocks (conjugation F E) (conjugation_sq F E) b c (x, y.val)
    (titsLift E a.perm * m * (titsLift E a.perm)⁻¹) (blockPos b d k i) (blockPos b d k j) =
      B.act (conjugation F E) (conjugation_sq F E) x k i j := by
  dsimp only
  by_cases hs : B.sign k = 0
  · have he (l : Fin (d.width k)) : (a.perm.symm (blockPos b d k l)).val =
        c.start (B.perm k) + l.val := by rw [preimage_left h hs, blockPos_val, Fin.val_cast]
    rw [interval_entry E _ _ _ _ he (blockPos_val d k), preimage_left h hs, preimage_left h hs,
      insertBlocks_left, BlockMap.act, Tempered.flipBy, ite_eq_left hs, BlockMap.read,
      cast_apply (B.size k)]
  · have he (l : Fin (d.width k)) : (a.perm.symm (blockPos b d k l)).val =
        size b n - (B.perm k).val + l.val := by rw [preimage_right h hs, reflected_val]
    rw [interval_entry E _ _ _ _ he (blockPos_val d k), preimage_right h hs, preimage_right h hs,
      insertBlocks_right, reflected_val, reflected_val, pow_add, pow_add,
      mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      BlockMap.act, Tempered.flipBy, ite_eq_right hs, glTwist_entry, BlockMap.read,
      cast_inv (B.size k), cast_apply (B.size k)]

private theorem middle_cast {l t : ℕ} (e : l = t) (y : points F E b (n - l))
    (i j : Index b (n - t)) :
    (cast (congrArg (fun r => ↥(points F E b (n - r))) e) y).val i j =
      y.val (i.cast (congrArg (fun r => size b (n - r)) e.symm))
        (j.cast (congrArg (fun r => size b (n - r)) e.symm)) := by
  subst t
  rfl

private theorem middle_entry (h : Corresponds b B a) (e : c.last = d.last)
    (x : c.Blocks E.Carrier) (y : points F E b (n - c.last)) (i j : Index b (n - d.last)) :
    let m := insertBlocks (conjugation F E) (conjugation_sq F E) b c (x, y.val)
    (titsLift E a.perm * m * (titsLift E a.perm)⁻¹) (middlePos b d i) (middlePos b d j) =
      (cast (congrArg (fun r => ↥(points F E b (n - r))) e) y).val i j := by
  have he (l : Index b (n - d.last)) : (a.perm.symm (middlePos b d l)).val = c.last + l.val := by
    rw [preimage_middle h e, middlePos_val, Fin.val_cast]
  dsimp only
  rw [interval_entry E _ _ _ _ he (middlePos_val d), preimage_middle h e, preimage_middle h e,
    insertBlocks_middle, middle_cast F E e]

/-- The simultaneous diagonal block charts and the pinned action on their GL
and residual unitary factors. -/
theorem action : ActionStatement.{u,v} := by
  intro p hp F E hFE hquad b n
  let φ : ∀ c : Cuts n, Chart F E b c :=
    fun c => productEquiv (conjugation F E) (conjugation_sq F E) b c
  refine ⟨φ, ?_, ?_⟩
  · intro c x y
    constructor
    · intro k
      exact Matrix.ext (insertBlocks_left (conjugation F E) (conjugation_sq F E) b c (x, y.val) k)
    · exact Matrix.ext (insertBlocks_middle (conjugation F E) (conjugation_sq F E) b c (x, y.val))
  intro c d B a h
  have e := h.choose_spec.1.1
  let w : Lift (standardParabolic F E b c) (standardParabolic F E b d) :=
    ⟨⟨titsLift E a.perm, lift_mem F E _ h.choose_spec.2.2.1⟩, carries F E h⟩
  refine ⟨e, w, (matrix_eq_lift E h.choose_spec.2.1).symm, ?_⟩
  intro x y
  let q : (standardParabolic F E b d).M := ⟨_, (w.carries _).mp (φ c (x, y)).property⟩
  suffices hq : q = φ d (B.act (conjugation F E) (conjugation_sq F E) x,
      cast (congrArg (fun r => ↥(points F E b (n - r))) e) y) from congrArg Subtype.val hq
  apply (φ d).symm.injective
  rw [MulEquiv.symm_apply_apply]
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  · exact initial_entry F E h x y k i j
  · exact middle_entry F E h e x y i j

end Langlands.Endoscopy.ClassicalTits.Unitary
