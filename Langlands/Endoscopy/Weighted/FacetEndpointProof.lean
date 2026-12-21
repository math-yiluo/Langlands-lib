import Langlands.Endoscopy.Weighted.FacetEndpoint
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform denominator for upper endpoints of rational cells -/

namespace Langlands.Endoscopy.Weighted.Facet

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A : ι → V →ₗ[ℚ] ℚ} {e : ℕ}

private theorem upperWall (he : 0 < e) (x : ℚ) :
    ∃ u, OnGrid e u ∧ x ≤ u ∧ ∀ z, OnGrid e z → x ≤ z → u ≤ z := by
  have h : 0 < (e : ℚ) := by exact_mod_cast he
  refine ⟨(⌈x * e⌉ : ℚ) / e, ⟨⌈x * e⌉, div_mul_cancel₀ _ h.ne'⟩,
    (le_div_iff₀ h).2 (Int.le_ceil _), ?_⟩
  rintro z ⟨n, hn⟩ hz
  rw [div_le_iff₀ h, hn, Int.cast_le, Int.ceil_le, ← hn]
  exact mul_le_mul_of_nonneg_right hz h.le

private theorem gridNeg {x : ℚ} (hx : OnGrid e x) : OnGrid e (-x) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨-n, by rw [neg_mul, hn, Int.cast_neg]⟩

/-- The first wall in the direction of a moving cut has positive hitting time.
All earlier nonnegative times satisfy every closed wall inequality. -/
private theorem firstWall (he : 0 < e) {x v : ℚ} (hx : ¬ OnGrid e x) (hv : v ≠ 0) :
    ∃ d : ℚ, 0 < d ∧ OnGrid e (x + d * v) ∧
      ∀ s : ℚ, 0 ≤ s → s ≤ d → CutClosure e x (x + s * v) := by
  rcases lt_or_gt_of_ne hv with h | h
  · obtain ⟨u, hu, hxu, hmin⟩ := upperWall he (-x)
    have hu' := gridNeg hu
    have hlt : -u < x := lt_of_le_of_ne (neg_le.mpr hxu) (fun h => hx (h ▸ hu'))
    let d := (-u - x) / v
    have hd : x + d * v = -u := by unfold d; rw [div_mul_cancel₀ _ hv]; ring
    refine ⟨d, div_pos_of_neg_of_neg (sub_neg.mpr hlt) h, hd.symm ▸ hu', ?_⟩
    intro s hs hsd z hz
    constructor
    · intro hzx
      have hz' : z ≤ -u := le_neg.mpr (hmin (-z) (gridNeg hz) (neg_le_neg hzx))
      exact hz'.trans (hd ▸ add_le_add_right (mul_le_mul_of_nonpos_right hsd h.le) x)
    · intro hxz
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs h.le)).trans hxz
  · obtain ⟨u, hu, hxu, hmin⟩ := upperWall he x
    have hlt : x < u := lt_of_le_of_ne hxu (fun h => hx (h.symm ▸ hu))
    let d := (u - x) / v
    have hd : x + d * v = u := by unfold d; rw [div_mul_cancel₀ _ hv]; ring
    refine ⟨d, div_pos (sub_pos.mpr hlt) h, hd.symm ▸ hu, ?_⟩
    intro s hs hsd z hz
    constructor
    · intro hzx
      exact hzx.trans (le_add_of_nonneg_right (mul_nonneg hs h.le))
    · intro hxz
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hsd h.le) x).trans
        (hd.le.trans (hmin z hz hxz))

private theorem closureTrans {x y z : V} (hxy : CellClosure A e x y)
    (hyz : CellClosure A e y z) : CellClosure A e x z := by
  intro i q hq
  exact ⟨(hyz i q hq).1 ∘ (hxy i q hq).1, (hyz i q hq).2 ∘ (hxy i q hq).2⟩

/-- A direction fixing the active cuts, but moving some cut, can be followed
until an additional cut is active. -/
private theorem nextFace [Finite ι] (he : 0 < e) {y w : V}
    (hw : ∀ i, OnGrid e (A i y) → A i w = 0) (hm : ∃ i, A i w ≠ 0) :
    ∃ d : ℚ, 0 < d ∧ CellClosure A e y (y + d • w) ∧
      ∃ i, OnGrid e (A i (y + d • w)) ∧ ¬ OnGrid e (A i y) := by
  let M := {i | A i w ≠ 0}
  have time (i : M) := firstWall he (x := A i y) (mt (hw i) i.property) i.property
  choose d hd hgrid hcut using time
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, -, hj⟩ := Set.exists_min_image Set.univ d (Set.toFinite _)
    ⟨⟨i, hi⟩, Set.mem_univ _⟩
  refine ⟨d j, hd j, ?_, j, ?_, mt (hw j) j.property⟩
  · intro k
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hk : A k w = 0
    · rw [hk, mul_zero, add_zero]
      exact CutClosure.refl _ _
    exact hcut ⟨k, hk⟩ _ (hd j).le (hj _ (Set.mem_univ _))
  · rw [map_add, map_smul, smul_eq_mul]
    exact hgrid j

/-- Every point is dominated in its closed cell by a vertex modulo the
common kernel. A maximal active set exists even if the cell is infinite. -/
private theorem dominatingVertex [Finite ι] (A : ι → V →ₗ[ℚ] ℚ) (t : ι)
    (he : 0 < e) (x : V) :
    ∃ y, CellClosure A e x y ∧ IsVertex A e y ∧ A t x ≤ A t y := by
  let active : V → Set ι := fun y => {i | OnGrid e (A i y)}
  let S := {y | CellClosure A e x y ∧ A t x ≤ A t y}
  obtain ⟨y, ⟨hxy, hty⟩, hmax⟩ := Set.Finite.exists_maximalFor' active S (Set.toFinite _)
    ⟨x, CellClosure.refl A e x, le_rfl⟩
  refine ⟨y, hxy, ?_, hty⟩
  have stop (w : V) (hw : ∀ i, OnGrid e (A i y) → A i w = 0) (ht : 0 ≤ A t w) :
      ∀ i, A i w = 0 := by
    intro i
    by_contra hi
    obtain ⟨d, hd, hyz, j, hj, hj'⟩ := nextFace he hw ⟨i, hi⟩
    have hz : y + d • w ∈ S := by
      refine ⟨closureTrans hxy hyz, hty.trans ?_⟩
      rw [map_add, map_smul, smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg hd.le ht)
    have hle : active y ≤ active (y + d • w) := by
      intro k hk
      change OnGrid e (A k (y + d • w))
      rw [map_add, map_smul, hw k hk, smul_zero, add_zero]
      exact hk
    exact hj' (hmax hz hle hj)
  intro w hw i
  rcases le_total 0 (A t w) with ht | ht
  · exact stop w hw ht i
  · have hw' : ∀ k, OnGrid e (A k y) → A k (-w) = 0 := by
      intro k hk
      rw [map_neg, hw k hk, neg_zero]
    simpa using stop (-w) hw' (by rw [map_neg]; exact neg_nonneg.mpr ht) i

/-- Clear the denominators in a span expression once for every grid and
for all points whose generating cuts are on that grid. -/
private theorem spanDenominator {L : V →ₗ[ℚ] ℚ}
    (h : L ∈ Submodule.span ℚ (Set.range A)) :
    ∃ n : ℕ, 0 < n ∧ ∀ (e : ℕ) (y : V), (∀ i, OnGrid e (A i y)) → OnGrid (n * e) (L y) := by
  induction h using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨i, rfl⟩ := hL
    exact ⟨1, Nat.one_pos, fun e y hy => by simpa using hy i⟩
  | zero => exact ⟨1, Nat.one_pos, fun e y _ => ⟨0, by simp⟩⟩
  | add L K _ _ ihL ihK =>
    obtain ⟨n, hn, hL⟩ := ihL
    obtain ⟨m, hm, hK⟩ := ihK
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    intro e y hy
    obtain ⟨a, ha⟩ := hL e y hy
    obtain ⟨b, hb⟩ := hK e y hy
    refine ⟨a * m + b * n, ?_⟩
    rw [LinearMap.add_apply, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ← ha, ← hb]
    simp only [Nat.cast_mul]
    ring
  | smul c L _ ih =>
    obtain ⟨n, hn, hL⟩ := ih
    refine ⟨c.den * n, Nat.mul_pos c.den_pos hn, ?_⟩
    intro e y hy
    obtain ⟨a, ha⟩ := hL e y hy
    refine ⟨c.num * a, ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, ← c.mul_den_eq_num, ← ha]
    simp only [Nat.cast_mul]
    ring

/-- There are finitely many possible active sets. At a vertex their
kernel condition puts the distinguished cut in their rational span. -/
private theorem vertexGrid [Finite ι] (A : ι → V →ₗ[ℚ] ℚ) (t : ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ (e : ℕ) (y : V), IsVertex A e y → OnGrid (N * e) (A t y) := by
  classical
  let B (s : Set ι) : s → V →ₗ[ℚ] ℚ := fun i => A i
  let S := {s : Set ι | A t ∈ Submodule.span ℚ (Set.range (B s))}
  let _ := Fintype.ofFinite S
  have clearFor (s : S) := spanDenominator (A := B s) (L := A t) s.property
  choose n hn hgrid using clearFor
  refine ⟨∏ s, n s, Finset.prod_pos fun s _ => hn s, ?_⟩
  intro e y hv
  let a := {i | OnGrid e (A i y)}
  have ha : a ∈ S := by
    apply mem_span_of_iInf_ker_le_ker (L := B a) (K := A t)
    intro w hw
    exact hv w (fun i hi => (Submodule.mem_iInf _).mp hw ⟨i, hi⟩) t
  let s : S := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hgrid s e y (fun i => i.property)
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ s)
  refine ⟨b * k, ?_⟩
  rw [hk, Int.cast_mul, Int.cast_natCast, ← hb]
  simp only [Nat.cast_mul]
  ring

/-- A nonempty family of values on one positive grid attains a maximum if bounded above. -/
private theorem gridMaximum {X : Type*} (f : X → ℚ) (P : X → Prop) (he : 0 < e)
    (hne : ∃ x, P x) (hg : ∀ x, P x → OnGrid e (f x)) (u : ℚ) (hu : ∀ x, P x → f x ≤ u) :
    ∃ y, P y ∧ ∀ x, P x → f x ≤ f y := by
  have h : 0 < (e : ℚ) := by exact_mod_cast he
  let Q := fun n : ℤ => ∃ x, P x ∧ f x * e = n
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := hg x hx
  have hb : ∃ m : ℤ, ∀ z, Q z → z ≤ m := by
    refine ⟨⌈u * e⌉, ?_⟩
    rintro z ⟨w, hw, hz⟩
    apply (Int.cast_le (R := ℚ)).mp
    rw [← hz]
    exact (mul_le_mul_of_nonneg_right (hu w hw) h.le).trans (Int.le_ceil _)
  obtain ⟨m, ⟨y, hy, hm⟩, hmax⟩ := Int.exists_greatest_of_bdd hb ⟨n, x, hx, hn⟩
  refine ⟨y, hy, ?_⟩
  intro w hw
  obtain ⟨k, hk⟩ := hg w hw
  rw [← mul_le_mul_iff_left₀ h, hk, hm, Int.cast_le]
  exact hmax k ⟨w, hw, hk⟩

/-- A positive weight on the original point preserves strict comparisons,
including at a wall containing the other endpoint. -/
private theorem interpolate {x y : V} (h : CellClosure A e x y) {s : ℚ}
    (hs : 0 < s) (hs' : s ≤ 1) : SameCell A e x (s • x + (1 - s) • y) := by
  have ht := sub_nonneg.mpr hs'
  constructor
  · intro i z hz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    constructor
    · intro hx
      have hy := (h i z hz).1 hx
      linarith only [mul_le_mul_of_nonneg_left hx hs.le, mul_le_mul_of_nonneg_left hy ht]
    · intro hx
      have hy := (h i z hz).2 hx
      linarith only [mul_le_mul_of_nonneg_left hx hs.le, mul_le_mul_of_nonneg_left hy ht]
  · intro i z hz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    constructor
    · intro hw
      by_contra! hx
      have hy := (h i z hz).2 hx.le
      linarith only [hw, mul_lt_mul_of_pos_left hx hs, mul_le_mul_of_nonneg_left hy ht]
    · intro hw
      by_contra! hx
      have hy := (h i z hz).1 hx.le
      linarith only [hw, mul_lt_mul_of_pos_left hx hs, mul_le_mul_of_nonneg_left hy ht]

private theorem approximate {x y : V} (h : CellClosure A e x y) (t : ι) (b : ℚ)
    (hb : b < A t y) : ∃ w, SameCell A e x w ∧ b < A t w := by
  by_cases hx : b < A t x
  · exact ⟨x, ⟨CellClosure.refl A e x, CellClosure.refl A e x⟩, hx⟩
  have hxy := sub_pos.mpr ((le_of_not_gt hx).trans_lt hb)
  obtain ⟨s, hs, hs'⟩ := exists_between (div_pos (sub_pos.mpr hb) hxy)
  have hs1 : s ≤ 1 := hs'.le.trans ((div_le_iff₀ hxy).mpr (by linarith))
  refine ⟨_, interpolate h hs hs1, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [(lt_div_iff₀ hxy).mp hs']

/-- The upper endpoint is attained at a vertex on a uniform grid and is
approached by rational points with all the original wall signs. -/
theorem endpointGrid : EndpointGridStatement := by
  intro ι V _ _ _ A t
  obtain ⟨N, hN, grid⟩ := vertexGrid A t
  refine ⟨N, hN, ?_⟩
  intro e he x
  let P := fun y => CellClosure A e x y ∧ IsVertex A e y
  obtain ⟨v, hxv, hv, -⟩ := dominatingVertex A t he x
  obtain ⟨u, hu, hxu, -⟩ := upperWall he (A t x)
  obtain ⟨y, ⟨hxy, hy⟩, hmax⟩ := gridMaximum (A t) P (Nat.mul_pos hN he)
    ⟨v, hxv, hv⟩ (fun z hz => grid e z hz.2) u (fun z hz => (hz.1 t u hu).2 hxu)
  refine ⟨y, hxy, hy, grid e y hy, ?_, approximate hxy t⟩
  intro z hxz
  obtain ⟨w, hzw, hw, hle⟩ := dominatingVertex A t he z
  exact hle.trans (hmax w ⟨closureTrans hxz hzw, hw⟩)

end Langlands.Endoscopy.Weighted.Facet
