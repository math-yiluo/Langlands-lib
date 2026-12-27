import Langlands.Endoscopy.Weighted.DiagramFirstDirection

/-! # An integral chamber adjacent to a given first-root wall -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootSymmetry
open Nonstandard
open scoped Classical

private theorem large {I : Type*} [Fintype I] (f : I → ℤ) : ∃ n : ℤ, ∀ i, |f i| < n := by
  refine ⟨(∑ i, |f i|) + 1,fun i => ?_⟩
  have h : |f i| ≤ ∑ j, |f j| :=
    Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  omega

private theorem dominates {a b n : ℤ} (h : |a| < n) (hb : b ≠ 0) :
    a + n * b ≠ 0 ∧ (a + n * b < 0 ↔ b < 0) := by
  have hn : 0 < n := lt_of_le_of_lt (abs_nonneg _) h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rcases hb.lt_or_gt with h'|h'
  · have := mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) hn.le
    rw [mul_neg_one] at this
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) hn.le
    rw [mul_one] at this
    omega

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Λ : Type*} [Group Λ] (a : DiagramRootSymmetry C Λ)

include hb in
private theorem same_ray (r s : Roots C) {m n : ℤ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ y, m * r.val y = n * s.val y) : r = s := by
  have he : C.Direction (m.toNat • (C.orbitAt hb r).χ) r :=
    (C.norm_direction hb r).nsmul (by omega)
  apply C.direction_unique hb he
  obtain ⟨d,hd,hd'⟩ := C.norm_direction hb r
  refine ⟨d * n,mul_pos hd hn,fun y => ?_⟩
  rw [map_nsmul,LinearMap.smul_apply,nsmul_eq_mul,Int.toNat_of_nonneg hm.le,hd',
    mul_left_comm,h,mul_assoc]

include hb in
theorem separate {i j : a.Pos} (hij : j ≠ i) : ∃ y, i.val.val y = 0 ∧ j.val.val y ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx,_⟩ := C.small_value hb i.val
  have he (y) : j.val.val x * i.val.val y = i.val.val x * j.val.val y := by
    have e := h (i.val.val y • x - i.val.val x • y) (by
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
    exact (mul_comm _ _).trans e
  rcases lt_trichotomy (j.val.val x) 0 with hj|hj|hj
  · have eq := same_ray hb i.val (a.orientation.opp j.val) (neg_pos.mpr hj) hx (fun y => by
      change _ = _ * (-j.val.val) y
      rw [LinearMap.neg_apply,neg_mul,mul_neg,he])
    exact (a.orientation.flip j.val).mp (eq ▸ i.property) j.property
  · obtain ⟨z,hz,_⟩ := C.small_value hb j.val
    exact (mul_pos hx hz).ne' ((he z).symm.trans (by rw [hj,zero_mul]))
  · exact hij (Subtype.ext (same_ray hb i.val j.val hj hx he).symm)

/-- A lattice point on exactly one of the unoriented root hyperplanes. -/
structure Wall (i : a.Pos) where
  y : G.Y
  zero : i.val.val y = 0
  regular : ∀ j : a.Pos, j ≠ i → j.val.val y ≠ 0

include hb in
theorem wall_exists (i : a.Pos) : Nonempty (a.Wall i) := by
  have aux (t : Finset a.Pos) : ∃ y, i.val.val y = 0 ∧ ∀ j ∈ t, j ≠ i → j.val.val y ≠ 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,map_zero _,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨y,hy,ht⟩ := ih
      by_cases h : j ≠ i ∧ j.val.val y = 0
      · obtain ⟨x,hx,hj⟩ := a.separate hb h.1
        obtain ⟨n,hn⟩ := large (fun k : a.Pos => k.val.val x)
        refine ⟨x + n • y, by rw [map_add,map_smul,hx,hy,smul_zero,add_zero], ?_⟩
        intro k hk hi
        rw [map_add,map_smul,smul_eq_mul]
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [h.2,mul_zero,add_zero]
          exact hj
        · exact (dominates (hn k) (ht k hk hi)).1
      · refine ⟨y,hy,?_⟩
        intro k hk hi
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact fun he => h ⟨hi,he⟩
        · exact ht k hk hi
  obtain ⟨y,hy,ht⟩ := aux Finset.univ
  exact ⟨⟨y,hy,fun j => ht j (Finset.mem_univ _)⟩⟩

/-- A regular cocharacter on the positive side of the specified wall.
Reflection changes only the sign of that direction. -/
structure AdjacentChamber (h : Λ) (i : a.Pos) where
  y : G.Y
  positive : 0 < i.val.val y
  regular : ∀ j : a.Pos, j.val.val y ≠ 0
  same : ∀ j : a.Pos, j ≠ i → (j.val.val (a.act h y) < 0 ↔ j.val.val y < 0)
  reverse : ∀ z, i.val.val (a.act h z) = -i.val.val z

include hb in
theorem adjacent_exists (h : Λ) (i : a.Pos) (fix : ∀ y, i.val.val y = 0 → a.act h y = y)
    (rev : ∀ y, i.val.val (a.act h y) = -i.val.val y) : Nonempty (a.AdjacentChamber h i) := by
  obtain ⟨w⟩ := a.wall_exists hb i
  obtain ⟨x,hx,_⟩ := C.small_value hb i.val
  obtain ⟨n,hn⟩ := large (fun j : a.Pos => |j.val.val x| + |j.val.val (a.act h x)|)
  have bound (j : a.Pos) : |j.val.val x| < n ∧ |j.val.val (a.act h x)| < n := by
    have h' := (le_abs_self _).trans_lt (hn j)
    have := abs_nonneg (j.val.val x)
    have := abs_nonneg (j.val.val (a.act h x))
    omega
  have hp : 0 < i.val.val (x + n • w.y) := by
    rw [map_add,map_smul,w.zero,smul_zero,add_zero]
    exact hx
  refine ⟨⟨x + n • w.y,hp,?_,?_,rev⟩⟩
  · intro j
    by_cases hj : j = i
    · exact hj.symm ▸ hp.ne'
    rw [map_add,map_smul,smul_eq_mul]
    exact (dominates (bound j).1 (w.regular j hj)).1
  · intro j hj
    rw [map_add,map_smul,fix w.y w.zero,map_add,map_smul,map_add,map_smul,
      smul_eq_mul]
    exact (dominates (bound j).2 (w.regular j hj)).2.trans
      (dominates (bound j).1 (w.regular j hj)).2.symm

include hb in
theorem first_chamber {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots C ε) (h : Λ) (i : a.Pos) (j : A.I)
    (hi : C.firstDirection hb hc j = i.val)
    (ha : ∀ y, a.act h y = G.datum.coreflection (C.barredIndex j) y) :
    Nonempty (a.AdjacentChamber h i) := by
  have he := (C.centralizerIndex_eq hb hc (j := C.barredIndex j) (r := i.val)).mp hi
  apply a.adjacent_exists hb h i
  · intro y hy
    have hz : G.datum.root' (C.barredIndex j) y = 0 := by
      rcases he with he|he <;> rw [he,hy]
      simp
    rw [ha, RootPairing.coreflection_apply,hz,zero_smul,sub_zero]
  · intro y
    have hr : G.datum.root' (C.barredIndex j) (a.act h y) = -G.datum.root' (C.barredIndex j) y := by
      rw [ha,RootPairing.coreflection_apply,map_sub,map_smul,RootPairing.root'_coroot_eq_pairing,
        RootPairing.pairing_same,smul_eq_mul]
      ring
    rcases he with he|he
    · rw [he] at hr
      exact hr
    · rw [he,he] at hr
      omega

namespace AdjacentChamber
variable {a} {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

def signs (j : a.Pos) : Bool := decide (j.val.val w.y < 0)

@[simp] theorem unchanged : w.signs i = false := by
  simp [signs,not_lt.mpr w.positive.le]

include w in
theorem negative : a.orientation.signs.neg h i = true := by
  have e : i.val.val.comp (a.act h) = -i.val.val := LinearMap.ext w.reverse
  rw [a.neg,e,a.flip _ i.val.property]
  exact not_not.mpr i.property

include w in
theorem back : a.orientation.signs.back h i = i := by
  apply Subtype.ext
  apply Subtype.ext
  rw [a.back,w.negative,ite_eq_left rfl,show i.val.val.comp (a.act h) = -i.val.val from
    LinearMap.ext w.reverse,neg_neg]

theorem single (j : a.Pos) : (a.orientation.signs.reorient w.signs).neg h j = true ↔ j = i := by
  rw [RootSigns.reorient_neg]
  by_cases hj : j = i
  · subst j
    simp [w.back,w.negative]
  have hs := w.same j hj
  have hne := w.regular (a.orientation.signs.back h j)
  rw [a.back] at hne
  have hb : w.signs (a.orientation.signs.back h j) =
      xor (a.orientation.signs.neg h j) (w.signs j) := by
    unfold signs
    rw [a.back]
    cases he : a.orientation.signs.neg h j <;>
      simp only [he,Bool.false_eq_true,ite_false,ite_true,LinearMap.comp_apply,
        LinearMap.neg_apply,Bool.false_xor,Bool.true_xor] at hne ⊢
    · simp only [hs]
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
  rw [hb]
  cases a.orientation.signs.neg h j <;> cases w.signs j <;> simp [hj]

end AdjacentChamber
end Langlands.Endoscopy.Weighted.DiagramRootSymmetry
