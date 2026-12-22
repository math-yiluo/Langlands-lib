import Langlands.Endoscopy.Classical.EvenOrthogonalRationalFlags

/-! # The scalar action on a single even orthogonal block -/

noncomputable section
set_option maxHeartbeats 1200000
open scoped Matrix Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open Comparison Cuts
universe u
variable {F : Type u} [Field F] {m n : ℕ} {d : Fˣ}

/-- The common isotropic subspace of dimension `i+1`. -/
def commonFlag (d : Fˣ) (i : Fin m) : StandardFlag m d := ⟨single i, none⟩

/-- No subspace is specified in the common chain. -/
def emptyCuts (m : ℕ) : Cuts m := ⟨∅, by simp⟩

/-- A single maximal isotropic subspace on the indicated side of the split fork. -/
def terminalFlag (m : ℕ) (z : {z : F // z ^ 2 = d.val}) : StandardFlag m d :=
  ⟨emptyCuts m, some z⟩

namespace ScalarAction

variable [NeZero (2 : F)] (g : GL (Coord m) F) (t : Fˣ)
local notation "T" => transport m F
local notation "A" => Matrix.toLin' g.val

/-- The diagonal description in the coordinates adapted to `s`. -/
def HasWeights (s : StandardFlag m d) (g : GL (Coord m) F) (t : Fˣ) : Prop :=
  ((basis s)⁻¹ * g * basis s).val =
    Matrix.diagonal fun j : Coord m => ((t ^ (-flagLabel s j) : Fˣ) : F)

theorem eigen {s : StandardFlag m d} (hg : HasWeights s g t) (j : Coord m)
    (x : Space m F) (hx : T x = (basis s).val *ᵥ Pi.single j 1) :
    A (T x) = ((t ^ (-flagLabel s j) : Fˣ) : F) • T x := by
  have he : g * basis s = basis s * ((basis s)⁻¹ * g * basis s) := by group
  rw [hx, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul, he, Units.val_mul,
    show ((basis s)⁻¹ * g * basis s).val = _ from hg, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

omit [NeZero (2 : F)] in
theorem paired (c : Cuts n) (r : F) (x : Space m F)
    (hl : ∀ k < c.last, A (T (leftAxis m r k)) = t.val • T (leftAxis m r k))
    (hr : ∀ k < c.last, A (T (rightAxis m r k)) = (t⁻¹).val • T (rightAxis m r k)) :
    A (T (c.pairedAction d (leftAxis m r) (rightAxis m r) 1 x)) =
      T (c.pairedAction d (leftAxis m r) (rightAxis m r) (fun _ => GeneralLinear.scalar t) x) := by
  simp only [pairedAction, map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  have hk : c.start b + i.val < c.last := SplitBC.LeviBlocks.blockPos_lt_last (b := .sp) c b i
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
    map_smul, hl _ hk, hr _ hk, ← map_inv]
  have hs (a : Fˣ) : (GeneralLinear.scalar (n := c.width b) a).val = Matrix.scalar _ a.val := rfl
  simp only [Pi.one_apply, inv_one, Units.val_one, Matrix.one_apply, hs, Matrix.scalar_apply,
    smul_smul]
  by_cases h : i = j
  · subst j
    simp only [ite_true, Matrix.diagonal_apply_eq, one_mul, mul_comm _ t.val, mul_comm _ (t⁻¹).val]
  · simp [h, Ne.symm h]

private theorem label_left {c : Cuts (m+1)} (hc : c.ends = {c.last}) (j : Coord m)
    (hj : j.val < c.last) : SplitBC.cutLabel .sp c j = -1 := by
  rw [SplitBC.cutLabel, ite_eq_left hj, hc]
  simp [Finset.filter_singleton, not_le.mpr hj]

private theorem coord_rev (i : Fin m) :
    (coord m (.inl (some i))).rev = coord m (.inr (some i)) := by
  rw [← pairPerm_coord_inl, pairPerm_of_ne (coord_inl_ne_mid i) (coord_inl_ne_mid' i)]

theorem common {i : Fin m} (hg : HasWeights (commonFlag d i) g t) (x : Space m F) :
    A (T ((single i).blockAction 1 (1 : full (m - (single i).last) d) x)) =
      T ((single i).blockAction (fun _ => GeneralLinear.scalar t) (1 : full (m - (single i).last) d) x) := by
  have hc : (single i).widen.ends = {(single i).widen.last} := by rw [last_widen, last_single]; rfl
  have hb : basis (commonFlag d i) = 1 := rfl
  have he (j : Index m) := eigen g t hg (coord m j) (Pi.single j 1)
    (by rw [hb, Units.val_one, Matrix.one_mulVec, transport_single])
  rw [blockAction, blockAction, map_add, map_add, map_add]
  congr 1
  · apply paired
    · intro k hk
      have hkm := lt_of_lt_of_le hk (SplitBC.last_le (single i))
      rw [leftAxis, dite_eq_left hkm, he]
      have h : flagLabel (commonFlag d i) (coord m (.inl (some ⟨k, hkm⟩))) = -1 :=
        label_left hc _ hk
      rw [h, neg_neg, zpow_one]
    · intro k hk
      have hkm := lt_of_lt_of_le hk (SplitBC.last_le (single i))
      rw [rightAxis, dite_eq_left hkm, he, ← coord_rev]
      have h : flagLabel (commonFlag d i) (coord m (.inl (some ⟨k, hkm⟩))) = -1 :=
        label_left hc _ hk
      rw [flagLabel, SplitBC.cutLabel_isSelfDual, neg_neg, ← flagLabel, h, zpow_neg_one]
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : flagLabel (commonFlag d i) (coord m ((single i).shift j)) = 0 := by
      change SplitBC.cutLabel .sp (single i).widen _ = 0
      rw [SplitBC.cutLabel, last_widen, Fin.val_rev]
      have hl := SplitBC.last_le (single i)
      rcases j with (_ | j) | (_ | j) <;>
        simp only [shift, Sum.map_inl, Sum.map_inr, Option.map_none, Option.map_some, coord_val,
          position, SplitBC.size] <;> split_ifs <;> omega
    have hfix := he ((single i).shift j)
    rw [hj, neg_zero, zpow_zero, Units.val_one, one_smul] at hfix
    generalize (1 : full (m - (single i).last) d).val (x ∘ (single i).shift) j = a
    rw [show Pi.single ((single i).shift j) a = a • Pi.single ((single i).shift j) (1 : F) by
      ext k; simp [Pi.single_apply], map_smul, map_smul, hfix]

omit [NeZero (2 : F)] in
private theorem wing_outer (r : F) (j : Coord m) (h : j ≠ mid m) (h' : j ≠ mid' m) :
    wingMap m r (Pi.single j 1) = Pi.single j 1 := by
  funext i
  rw [wingMap_apply, Pi.single_eq_of_ne h.symm, Pi.single_eq_of_ne h'.symm]
  split_ifs with u v
  · simp [u, h.symm]
  · simp [v, h'.symm]
  · rfl

omit [NeZero (2 : F)] in
private theorem wing_axes (r : F) (j : Coord m) (hj : j.val ≤ m) :
    T (leftAxis m r j.val) = wingMap m r (Pi.single j 1) ∧
    T (rightAxis m r j.val) = wingMap m r (Pi.single j.rev 1) := by
  rcases hj.eq_or_lt with h | h
  · have ej : j = mid m := Fin.ext h
    rw [ej, val_mid, rev_mid, leftAxis, rightAxis, dite_eq_right (lt_irrefl m),
      dite_eq_right (lt_irrefl m), map_add, map_add, transport_single, transport_single,
      transport_single, coord_inl_none, coord_inr_none]
    constructor <;> funext i <;> by_cases h₁ : i = mid m
      <;> by_cases h₂ : i = mid' m
      <;> simp [wingMap_apply, h₁, h₂, mid_ne_mid' m, (mid_ne_mid' m).symm]
  · let k : Fin m := ⟨j.val, h⟩
    have hjl : j = coord m (.inl (some k)) := Fin.ext rfl
    have hjr : j.rev = coord m (.inr (some k)) := by rw [hjl, coord_rev]
    rw [leftAxis, rightAxis, dite_eq_left h, dite_eq_left h, transport_single, transport_single,
      hjr, congrArg (fun x => Pi.single x (1 : F)) hjl,
      wing_outer r _ (coord_inl_ne_mid k) (coord_inl_ne_mid' k),
      wing_outer r _ (coord_inr_ne_mid k) (coord_inr_ne_mid' k)]
    exact ⟨rfl, rfl⟩

theorem terminal {z : {z : F // z ^ 2 = d.val}} (hg : HasWeights (terminalFlag m z) g t)
    (x : Space m F) :
    A (T ((emptyCuts m).wingAction z 1 x)) =
      T ((emptyCuts m).wingAction z (fun _ => GeneralLinear.scalar t) x) := by
  have hc : (emptyCuts m).finish.ends = {(emptyCuts m).finish.last} := by
    rw [last_finish]; rfl
  have hb : basis (terminalFlag m z) = wingBasis m z.val (wing_ne_zero z) := rfl
  have he (j : Coord m) (v : Space m F) (hv : T v = wingMap m z.val (Pi.single j 1)) :=
    eigen g t hg j v (by rw [hb, ← Matrix.toLin'_apply, toLin'_wingBasis, hv])
  apply paired
  · intro k hk
    have hkm := hk
    rw [last_finish] at hkm
    let j : Coord m := ⟨k, by simp only [SplitBC.size]; omega⟩
    have h : flagLabel (terminalFlag m z) j = -1 := label_left hc j hk
    rw [he j _ (wing_axes z.val j (Nat.le_of_lt_succ hkm)).1, h, neg_neg, zpow_one]
  · intro k hk
    have hkm := hk
    rw [last_finish] at hkm
    let j : Coord m := ⟨k, by simp only [SplitBC.size]; omega⟩
    have h : flagLabel (terminalFlag m z) j = -1 := label_left hc j hk
    rw [he j.rev _ (wing_axes z.val j (Nat.le_of_lt_succ hkm)).2, flagLabel,
      SplitBC.cutLabel_isSelfDual, neg_neg, ← flagLabel, h, zpow_neg_one]

end ScalarAction
end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
