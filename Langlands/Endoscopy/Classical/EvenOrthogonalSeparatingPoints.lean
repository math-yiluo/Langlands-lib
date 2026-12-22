import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlags
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof

/-! # Special orthogonal elements separating the single-space flag stabilizers -/

noncomputable section
set_option maxHeartbeats 1200000
open scoped Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Separation
open EpsilonHermitianForm
universe u
variable {F : Type u} [Field F] [CharZero F] {m : ℕ} (d : Fˣ)
local notation "B" => form m d
local notation "V" => Space m F
local notation "e" i => (Pi.single (Sum.inl (some i)) 1 : Space m F)
local notation "f" i => (Pi.single (Sum.inr (some i)) 1 : Space m F)

/-- Squaring an orthogonal shear gives a determinant-one isometry. -/
theorem shift_exists (v y : V) (hv : B v v = 0) (hy : B y v = 0) :
    ∃ g : special m d, ∀ x, g.val.val x =
      x + (4 * B x v) • y - (4 * B x y + 8 * B x v * B y y) • v := by
  let L : V →ₗ[F] V := LinearMap.id + ((2 : F) • (B).flipApply v).smulRight y -
    ((2 : F) • (B).flipApply y + (2 * B y y) • (B).flipApply v).smulRight v
  have he (x : V) : L x = x + (2 * B x v) • y - (2 * B x y + 2 * B y y * B x v) • v := rfl
  have hvy := (B).apply_eq_zero_comm.mp hy
  have hs (x z : V) : B x z = B z x := by simpa using (B).conj_swap z x
  have hi (x z : V) : B (L x) (L z) = B x z := by
    simp only [he, map_sub_left, map_add_left, map_smul_left, map_sub_right, map_add_right,
      map_smul_right, RingInvo.conj_id_apply, hv, hy, hvy, hs y z, hs v z]
    ring
  let a : full m d := ofLinearMap (form_nondegenerate m d) L hi
  refine ⟨⟨a * a, ?_⟩, fun x => ?_⟩
  · rw [special, MonoidHom.mem_ker, map_mul, ← sq]
    exact Units.ext (sq_eq_one_iff.mpr (det_eq_one_or_neg_one a))
  · change L (L x) = _
    funext j
    simp only [he, map_sub_left, map_add_left, map_smul_left, hv, hy, hvy,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

omit [CharZero F] in
private theorem e_pair (i : Fin m) (y : V) : B (e i) y = y (.inr (some i)) := by
  change pairing m d _ _ = _
  simp [pairing, Pi.single_apply]

omit [CharZero F] in
private theorem f_pair (i : Fin m) (x : V) : B x (f i) = x (.inl (some i)) := by
  change pairing m d _ _ = _
  simp [pairing, Pi.single_apply]

omit [CharZero F] in
private theorem flag_zero {k : ℕ} {p : Index m} (hp : ∀ j : Fin m, j.val < k → p ≠ .inl (some j))
    {x : V} (hx : x ∈ flag m F k) : x p = 0 := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j,hj,rfl⟩ := hw
    exact Pi.single_eq_of_ne (hp j hj) _
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Pi.add_apply, ha, hb, zero_add]
  | smul _ _ _ ha => rw [Pi.smul_apply, ha, smul_zero]

omit [CharZero F] in
private theorem flag_mem {k : ℕ} {g : special m d}
    (h : ∀ j : Fin m, j.val < k → g.val.val (e j) ∈ flag m F k) :
    g.val ∈ (B).siegelParabolic (flag m F k) := by
  apply mem_siegelParabolic_of_le
  intro x hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨j,hj,rfl⟩ := hw; exact h j hj
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha

/-- All common spaces except the one of dimension `i+1` are preserved. -/
theorem common (i : Fin m) :
    ∃ g : special m d, ∀ k ≤ m, g.val ∈ (B).siegelParabolic (flag m F k) ↔ k ≠ i.val+1 := by
  let p : Index m := if h : i.val + 1 < m then .inl (some ⟨i.val+1, h⟩) else .inl none
  let y : V := Pi.single p 1
  have hp (j : Fin m) (hj : j.val < i.val + 1) : p ≠ .inl (some j) := by
    unfold p
    split <;> simp [Fin.ext_iff]; omega
  have hp' (j : Fin m) : p ≠ .inr (some j) := by unfold p; split <;> simp
  have hy (j : Fin m) : B (e j) y = 0 := by
    unfold y; rw [e_pair, Pi.single_eq_of_ne (hp' j).symm]
  obtain ⟨g, hg⟩ := shift_exists d (f i) y (by rw [f_pair]; simp)
    (by unfold y; rw [f_pair, Pi.single_eq_of_ne (hp i (Nat.lt_succ_self _)).symm])
  refine ⟨g, fun k hk => ⟨?_, ?_⟩⟩
  · rintro h rfl
    have hj : (e i) ∈ flag m F (i.val+1) := Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩
    have he := flag_zero hp (apply_mem_of_mem_siegelParabolic h hj)
    rw [hg, e_pair] at he
    simp [y, hp i (Nat.lt_succ_self _), hp' i] at he
  · intro hn
    apply flag_mem
    intro j hj
    have he : (e j) ∈ flag m F k := Submodule.subset_span ⟨j,hj,rfl⟩
    rw [hg, hy, e_pair]
    by_cases hji : j = i
    · subst j
      have hi : i.val+1 < k := by omega
      have hiy : y ∈ flag m F k := by
        refine Submodule.subset_span ⟨⟨i.val+1, hi.trans_le hk⟩, hi, ?_⟩
        simp [y, p, hi.trans_le hk]
      have hyy := ((flagStatement F m d).1 k hk).2.1 y hiy y hiy
      simp only [hyy, mul_zero, zero_add, zero_smul, sub_zero]
      exact Submodule.add_mem _ he (Submodule.smul_mem _ _ hiy)
    · simpa [Pi.single_apply, Ne.symm hji] using he

/-- A special isometry that moves exactly the common space of dimension `i+1`. -/
def commonPoint (i : Fin m) := (common d i).choose

theorem commonPoint_mem (i : Fin m) (k : ℕ) (hk : k ≤ m) :
    (commonPoint d i).val ∈ (B).siegelParabolic (flag m F k) ↔ k ≠ i.val + 1 :=
  (common d i).choose_spec k hk

theorem commonPoint_completion (i : Fin m) (hi : i.val + 1 < m) {r : F} (hr : r ^ 2 = d.val) :
    (commonPoint d i).val ∈ (B).siegelParabolic (completion m r) :=
  stabilizes_completion (commonPoint d i).property ((commonPoint_mem d i m le_rfl).mpr hi.ne') hr

/-- A shear in the opposite isotropic line separates the two completions. -/
theorem terminal (hm : 0 < m) (z : {z : F // z ^ 2 = d.val}) :
    ∃ g : special m d, (∀ k < m, g.val ∈ (B).siegelParabolic (flag m F k)) ∧
      ∀ r : {r : F // r ^ 2 = d.val}, g.val ∈ (B).siegelParabolic (completion m r.val) ↔ z ≠ r := by
  let i : Fin m := ⟨m - 1, by omega⟩
  let w := -z.val
  have hw : w ^ 2 = d.val := by rw [show w = -z.val from rfl, neg_sq, z.property]
  let y : V := Pi.single (.inl none) w + Pi.single (.inr none) 1
  have hy : y ∈ completion m w :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨hdim, hiso, hne, _⟩ := (flagStatement F m d).2.2 w hw
  obtain ⟨g,hg⟩ := shift_exists d (f i) y (by rw [f_pair]; simp) (by rw [f_pair]; simp [y])
  have hyy := hiso y hy y hy
  refine ⟨g, ?_, fun r => ⟨?_, ?_⟩⟩
  · intro k hk
    apply flag_mem
    intro j hj
    have hji : j ≠ i := by apply ne_of_lt; change j.val < m - 1; omega
    have he : (e j) ∈ flag m F k := Submodule.subset_span ⟨j,hj,rfl⟩
    rw [hg, e_pair, e_pair]
    simpa [y, Pi.single_apply, hji.symm] using he
  · rintro hs rfl
    have hu : (e i) ∈ flag m F m := Submodule.subset_span ⟨i, i.isLt, rfl⟩
    have hu' : (e i) ∈ completion m z.val := Submodule.mem_sup_left hu
    have h := apply_mem_of_mem_siegelParabolic hs hu'
    rw [hg, hiso _ (Submodule.mem_sup_left hu) _ hy, hyy, e_pair] at h
    simp only [Pi.single_eq_same, mul_one, mul_zero, zero_add, zero_smul, sub_zero] at h
    have hy' : y ∈ completion m z.val :=
      ((completion m z.val).smul_mem_iff (by norm_num : (4 : F) ≠ 0)).mp
        ((Submodule.add_mem_iff_right _ hu').mp h)
    apply hne
    rw [show -w = z.val from neg_neg _]
    refine Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left ?_) ?_
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hy'
    · exact hdim.trans (((flagStatement F m d).2.2 z.val z.property).1.symm)
  · intro hne'
    have hr : r.val = w := (sq_eq_sq_iff_eq_or_eq_neg.mp (r.property.trans z.property.symm)).resolve_left
      (fun h => hne' (Subtype.ext h.symm))
    rw [hr]
    apply mem_siegelParabolic_of_le
    intro x hx
    rw [hg, hiso _ hx _ hy, hyy, mul_zero, mul_zero, zero_add, zero_smul, sub_zero]
    exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy)

/-- A special isometry moving the indicated completion and fixing its opposite. -/
def terminalPoint (hm : 0 < m) (z : {z : F // z ^ 2 = d.val}) := (terminal d hm z).choose

theorem terminalPoint_flag (hm : 0 < m) (z : {z : F // z ^ 2 = d.val}) (k : ℕ) (hk : k < m) :
    (terminalPoint d hm z).val ∈ (B).siegelParabolic (flag m F k) :=
  (terminal d hm z).choose_spec.1 k hk

theorem terminalPoint_mem (hm : 0 < m) (z r : {z : F // z ^ 2 = d.val}) :
    (terminalPoint d hm z).val ∈ (B).siegelParabolic (completion m r.val) ↔ z ≠ r :=
  (terminal d hm z).choose_spec.2 r

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Separation
