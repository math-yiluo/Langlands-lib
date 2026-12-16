import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagProof
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry

/-! # Standard partial flags in the even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open EpsilonHermitianForm

variable {m : ℕ} {F : Type*} [Field F] {d : Fˣ}

namespace StandardFlag

private theorem mem_P {s : StandardFlag m d} {g : full m d} : g ∈ s.connectedP ↔
    g ∈ special m d ∧
    (∀ k ∈ s.cuts.ends, g ∈ (form m d).siegelParabolic (flag m F k)) ∧
    ∀ r ∈ s.wing, g ∈ (form m d).siegelParabolic (completion m r.val) := by
  simp only [connectedP, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun k hk => h _ (.inl ⟨k, hk, rfl⟩),
    fun r hr => h _ (.inr ⟨r, hr, rfl⟩)⟩, ?_⟩
  rintro ⟨hc, hw⟩ _ (⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact hc k hk
  · exact hw r hr

private theorem mem_M {s : StandardFlag m d} {g : full m d} : g ∈ s.connectedM ↔
    g ∈ s.connectedP ∧
    (∀ k ∈ s.cuts.ends, g ∈ (form m d).siegelParabolic (oppositeFlag m F k)) ∧
    ∀ r ∈ s.wing, g ∈ (form m d).siegelParabolic (oppositeCompletion m r.val) := by
  simp only [connectedM, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun k hk => h _ (.inl ⟨k, hk, rfl⟩),
    fun r hr => h _ (.inr ⟨r, hr, rfl⟩)⟩, ?_⟩
  rintro ⟨hc, hw⟩ _ (⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact hc k hk
  · exact hw r hr

private theorem flag_le {k l : ℕ} (h : k ≤ l) : flag m F k ≤ flag m F l := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans_le h, rfl⟩

private theorem comparable (s : StandardFlag m d) :
    ∀ V ∈ s.spaces, ∀ W ∈ s.spaces, V ≤ W ∨ W ≤ V := by
  rintro _ (⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩) _ (⟨l, hl, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact (le_total k l).imp flag_le flag_le
  · exact .inl ((flag_le (s.cuts.bounds k hk).2).trans le_sup_left)
  · exact .inr ((flag_le (s.cuts.bounds l hl).2).trans le_sup_left)
  · rw [Option.mem_unique hr ht]
    exact .inl le_rfl

private theorem conj_stab {a : full m d} {V W : Submodule F (Space m F)}
    (h : V.map a.val.toLinearMap = W) (g : full m d) :
    a * g * a⁻¹ ∈ (form m d).siegelParabolic W ↔ g ∈ (form m d).siegelParabolic V := by
  subst W
  rw [mem_siegelParabolic_iff, ← map_isometryGroup_mul, inv_mul_cancel_right,
    map_isometryGroup_mul, mem_siegelParabolic_iff]
  exact (Submodule.map_injective_of_injective (f := a.val.toLinearMap) a.val.injective).eq_iff

private theorem conj_special (a g : full m d) :
    a * g * a⁻¹ ∈ special m d ↔ g ∈ special m d := by
  rw [special, MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    mul_comm (det m d a), mul_inv_cancel_right]

/-- Exchange each pair of hyperbolic vectors, leaving the binary plane fixed. -/
private theorem exchange (m : ℕ) (d : Fˣ) :
    ∃ a : full m d, Commute a (epsilon m d) ∧
      (∀ k, (flag m F k).map a.val.toLinearMap = oppositeFlag m F k) ∧
      ∀ r : F, (completion m (-r)).map a.val.toLinearMap = oppositeCompletion m r := by
  let p : Index m → Index m
    | .inl (some i) => .inr (some i)
    | .inr (some i) => .inl (some i)
    | i => i
  have hp : Function.Involutive p := by rintro ((_ | i) | (_ | i)) <;> rfl
  let e : Space m F ≃ₗ[F] Space m F :=
    { toFun := fun v => v ∘ p
      invFun := fun v => v ∘ p
      left_inv := fun v => funext fun i => congrArg v (hp i)
      right_inv := fun v => funext fun i => congrArg v (hp i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : e ∈ full m d := by
    intro v w
    change pairing m d (v ∘ p) (w ∘ p) = pairing m d v w
    simp only [pairing, Function.comp_apply, p]
    congr 1
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  have hf (k : ℕ) : (flag m F k).map e.toLinearMap = oppositeFlag m F k := by
    have h (i : Fin m) : e.toLinearMap (Pi.single (.inl (some i)) 1) =
        Pi.single (.inr (some i)) 1 := by
      funext j
      rcases j with (_ | j) | (_ | j) <;> simp [e, p, Pi.single_apply]
    rw [flag, Submodule.map_span, oppositeFlag]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, h i⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, h i⟩
  refine ⟨⟨e, he⟩, ?_, hf, ?_⟩
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change (reflect m F v) ∘ p = reflect m F (v ∘ p)
    funext j
    rcases j with (_ | j) | (_ | j) <;> simp [reflect, p]
  · intro r
    change (completion m (-r)).map e.toLinearMap = _
    rw [completion, Submodule.map_sup, hf, oppositeCompletion, Submodule.map_span,
      Set.image_singleton]
    have h (x : F) : e.toLinearMap (Pi.single (.inl none) x + Pi.single (.inr none) 1) =
        Pi.single (.inl none) x + Pi.single (.inr none) 1 := by
      funext j
      rcases j with (_ | j) | (_ | j) <;> simp [e, p]
    rw [h]

variable [CharZero F]

private theorem stabilizes_opposite {g : full m d} (hg : g ∈ special m d)
    (hs : g ∈ (form m d).siegelParabolic (oppositeFlag m F m)) {r : F}
    (hr : r ^ 2 = d.val) : g ∈ (form m d).siegelParabolic (oppositeCompletion m r) := by
  obtain ⟨a, _, hf, hw⟩ := exchange m d
  let b := a⁻¹ * g * (a⁻¹)⁻¹
  have hb : a * b * a⁻¹ = g := by simp [b, ← mul_assoc]
  have h : b ∈ (form m d).siegelParabolic (flag m F m) :=
    (conj_stab (hf m) b).mp (by rwa [hb])
  have h' := stabilizes_completion ((conj_special a⁻¹ g).mpr hg) h (r := -r) (by rwa [neg_sq])
  exact hb ▸ (conj_stab (hw r) b).mpr h'

private theorem standard (s : StandardFlag m d) :
    standardBorel m d ≤ s.connectedP ∧ standardTorus m d ≤ s.connectedM := by
  have hP : standardBorel m d ≤ s.connectedP := by
    rintro _ ⟨g, hg, rfl⟩
    refine mem_P.mpr ⟨g.property, fun k hk => ?_, fun r _ => ?_⟩
    · exact Subgroup.mem_iInf.mp hg ⟨k, Nat.lt_succ_of_le (s.cuts.bounds k hk).2⟩
    · exact ((flagStatement F m d).2.2 _ r.property).2.2.2.2 g hg
  refine ⟨hP, fun g hg => ?_⟩
  have h := Subgroup.mem_iInf.mp hg.2
  refine mem_M.mpr ⟨hP hg.1, fun k hk => h ⟨k, Nat.lt_succ_of_le (s.cuts.bounds k hk).2⟩,
    fun r _ => stabilizes_opposite (mem_P.mp (hP hg.1)).1 (h (Fin.last m)) r.property⟩

omit [CharZero F] in
private theorem conj_wing (s : StandardFlag m d) (W : F → Submodule F (Space m F))
    (h : ∀ r : F, r ^ 2 = d.val → (W r).map (epsilon m d).val.toLinearMap = W (-r))
    (g : full m d) :
    (∀ r ∈ s.flip.wing, epsilon m d * g * (epsilon m d)⁻¹ ∈ (form m d).siegelParabolic (W r.val)) ↔
      ∀ r ∈ s.wing, g ∈ (form m d).siegelParabolic (W r.val) := by
  cases he : s.wing with
  | none => simp [flip, he]
  | some r => simpa [flip, he] using conj_stab (h _ r.property) g

private theorem conj_flags (s : StandardFlag m d) :
    s.connectedP.map (MulAut.conj (epsilon m d)).toMonoidHom = s.flip.connectedP ∧
    s.connectedM.map (MulAut.conj (epsilon m d)).toMonoidHom = s.flip.connectedM := by
  let e := epsilon m d
  have hf (k : ℕ) (hk : k ≤ m) : (flag m F k).map e.val.toLinearMap = flag m F k :=
    ((flagStatement F m d).1 k hk).2.2
  have hw (r : F) (hr : r ^ 2 = d.val) :
      (completion m r).map e.val.toLinearMap = completion m (-r) :=
    ((flagStatement F m d).2.2 r hr).2.2.2.1
  have hP (g : full m d) : e * g * e⁻¹ ∈ s.flip.connectedP ↔ g ∈ s.connectedP := by
    rw [mem_P, mem_P, conj_special, conj_wing s _ hw]
    exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k =>
      forall_congr' fun hk => conj_stab (hf k (s.cuts.bounds k hk).2) g
  obtain ⟨a, ha, hfa, hwa⟩ := exchange m d
  have hf' (k : ℕ) (hk : k ≤ m) :
      (oppositeFlag m F k).map e.val.toLinearMap = oppositeFlag m F k := by
    rw [← hfa, ← map_isometryGroup_mul, show e * a = a * e from ha.symm.eq,
      map_isometryGroup_mul, hf k hk]
  have hw' (r : F) (hr : r ^ 2 = d.val) :
      (oppositeCompletion m r).map e.val.toLinearMap = oppositeCompletion m (-r) := by
    rw [← hwa, ← map_isometryGroup_mul, show e * a = a * e from ha.symm.eq,
      map_isometryGroup_mul, hw (-r) (by rwa [neg_sq]), hwa]
  have hM (g : full m d) : e * g * e⁻¹ ∈ s.flip.connectedM ↔ g ∈ s.connectedM := by
    rw [mem_M, mem_M, hP, conj_wing s _ hw']
    exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k =>
      forall_congr' fun hk => conj_stab (hf' k (s.cuts.bounds k hk).2) g
  have eq_map (H K : Subgroup (full m d)) (h : ∀ g, e * g * e⁻¹ ∈ K ↔ g ∈ H) :
      H.map (MulAut.conj e).toMonoidHom = K := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mpr hx
    · intro hg
      obtain ⟨x, rfl⟩ := (MulAut.conj e).surjective g
      exact ⟨x, (h x).mp hg, rfl⟩
  exact ⟨eq_map _ _ hP, eq_map _ _ hM⟩

omit [CharZero F] in
private theorem at_last (c : Cuts m) (h : c.last = m) (U : ℕ → Submodule F (Space m F))
    (h₀ : U 0 = ⊥) {g : full m d} (hc : ∀ k ∈ c.ends, g ∈ (form m d).siegelParabolic (U k)) :
    g ∈ (form m d).siegelParabolic (U m) := by
  rw [← congrArg U h]
  rcases c.ends.eq_empty_or_nonempty with hempty | hne
  · simp [Cuts.last, hempty, h₀, mem_siegelParabolic_iff]
  · obtain ⟨k, hk, hlast⟩ := Finset.sup_mem_of_nonempty (f := id) hne
    exact (show k = c.last from hlast) ▸ hc k hk

private theorem erase (s : StandardFlag m d) (h : s.cuts.last = m) :
    s.connectedP = s.eraseWing.connectedP ∧ s.connectedM = s.eraseWing.connectedM := by
  have hP : s.connectedP = s.eraseWing.connectedP := by
    ext g
    rw [mem_P, mem_P]
    constructor
    · exact fun ⟨hg, hc, _⟩ => ⟨hg, hc, by simp [eraseWing]⟩
    · rintro ⟨hg, hc, _⟩
      have hs := at_last s.cuts h (flag m F) (by simp [flag]) (g := g) hc
      exact ⟨hg, hc, fun r _ => stabilizes_completion hg hs r.property⟩
  refine ⟨hP, ?_⟩
  ext g
  rw [mem_M, mem_M, ← hP]
  constructor
  · exact fun ⟨hg, hc, _⟩ => ⟨hg, hc, by simp [eraseWing]⟩
  · rintro ⟨hg, hc, _⟩
    have hs := at_last s.cuts h (oppositeFlag m F) (by simp [oppositeFlag]) (g := g) hc
    exact ⟨hg, hc, fun r _ => stabilizes_opposite (mem_P.mp hg).1 hs r.property⟩

/-- The shear defined by a pair of mutually orthogonal isotropic vectors. -/
private theorem shear (v y : Space m F) (hv : form m d v v = 0) (hy : form m d y y = 0)
    (hvy : form m d v y = 0) :
    ∃ a : full m d, ∀ z, a.val z = z + form m d z v • y - form m d z y • v := by
  let B := form m d
  let L := LinearMap.id + (B.flipApply v).smulRight y - (B.flipApply y).smulRight v
  have sym (x z : Space m F) : B x z = B z x := by
    simpa using B.conj_swap z x
  have hL (z : Space m F) : L z = z + B z v • y - B z y • v := rfl
  have h (x z : Space m F) : B (L x) (L z) = B x z := by
    have hyv : B y v = 0 := (sym y v).trans hvy
    change B v v = 0 at hv
    change B y y = 0 at hy
    change B v y = 0 at hvy
    simp only [hL, map_sub_left, map_add_left, map_smul_left, map_sub_right, map_add_right,
      map_smul_right, RingInvo.conj_id_apply, hv, hy, hvy, hyv, sym y z, sym v z]
    ring
  exact ⟨ofLinearMap (form_nondegenerate m d) L h, hL⟩

private theorem separates (c : Cuts m) (hc : c.last < m) (r : F) (hr : r ^ 2 = d.val) :
    ∃ g ∈ special m d, (∀ k ∈ c.ends, g ∈ (form m d).siegelParabolic (flag m F k)) ∧
      g ∈ (form m d).siegelParabolic (completion m r) ∧
      g ∉ (form m d).siegelParabolic (completion m (-r)) := by
  let i : Fin m := ⟨c.last, hc⟩
  let u : Space m F := Pi.single (.inl (some i)) 1
  let v : Space m F := Pi.single (.inr (some i)) 1
  let y : Space m F := Pi.single (.inl none) r + Pi.single (.inr none) 1
  have hy : y ∈ completion m r :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨hdim, hiso, hne, _⟩ := (flagStatement F m d).2.2 r hr
  have hv : form m d v v = 0 := by
    change pairing m d v v = 0
    simp [pairing, v]
  have hvy : form m d v y = 0 := by
    change pairing m d v y = 0
    simp [pairing, v, y]
  obtain ⟨a, ha⟩ := shear v y hv (hiso _ hy _ hy) hvy
  refine ⟨a * a, ?_, ?_, ?_, ?_⟩
  · change det m d (a * a) = 1
    rw [map_mul, ← sq]
    apply Units.ext
    exact sq_eq_one_iff.mpr (det_eq_one_or_neg_one a)
  · intro k hk
    suffices a ∈ (form m d).siegelParabolic (flag m F k) from mul_mem this this
    apply mem_siegelParabolic_of_le
    intro z hz
    have hz' : form m d z v = 0 := by
      induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        have hk' : k ≤ c.last := Finset.le_sup (f := id) hk
        have hji : j ≠ i := ne_of_lt (hj.trans_le hk' : j < i)
        change pairing m d _ v = 0
        simp [pairing, v, Pi.single_apply, Ne.symm hji]
      | zero => exact map_zero_left _ _
      | add _ _ _ _ hx hw => rw [map_add_left, hx, hw, add_zero]
      | smul _ _ _ hx => rw [map_smul_left, hx, mul_zero]
    have hz'' : z ∈ completion m r :=
      ((flag_le (c.bounds k hk).2).trans (show flag m F m ≤ completion m r from le_sup_left)) hz
    rwa [ha, hz', hiso z hz'' y hy, zero_smul, zero_smul, add_zero, sub_zero]
  · suffices a ∈ (form m d).siegelParabolic (completion m r) from mul_mem this this
    apply mem_siegelParabolic_of_le
    intro z hz
    rw [ha, hiso z hz y hy, zero_smul, sub_zero]
    exact Submodule.add_mem _ hz (Submodule.smul_mem _ _ hy)
  · intro hs
    have hu : u ∈ flag m F m := Submodule.subset_span ⟨i, i.isLt, rfl⟩
    have hu' : u ∈ completion m (-r) := Submodule.mem_sup_left hu
    have huv : form m d u v = 1 := by
      change pairing m d u v = 1
      simp [pairing, u, v, Pi.single_apply]
    have hau : a.val u = u + y := by
      rw [ha, huv, hiso u (Submodule.mem_sup_left hu) y hy, one_smul, zero_smul, sub_zero]
    have hay : a.val y = y := by
      rw [ha, ((form m d).apply_eq_zero_comm.mp hvy), hiso y hy y hy, zero_smul,
        zero_smul, add_zero, sub_zero]
    have hm := apply_mem_of_mem_siegelParabolic hs hu'
    rw [isometryGroup_coe_mul_apply, hau, map_add, hau, hay, add_assoc] at hm
    have hy' : y ∈ completion m (-r) := by
      apply ((completion m (-r)).smul_mem_iff (two_ne_zero (α := F))).mp
      rw [two_smul]
      exact (Submodule.add_mem_iff_right _ hu').mp hm
    apply hne
    refine Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left ?_) ?_
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hy'
    · exact hdim.trans (((flagStatement F m d).2.2 (-r) (by rwa [neg_sq])).1.symm)

private theorem criterion (s : StandardFlag m d) :
    s.connectedP = s.flip.connectedP ↔ s.wing = none ∨ s.cuts.last = m := by
  constructor
  · intro he
    cases h : s.wing with
    | none => exact .inl rfl
    | some r =>
      right
      have hle : s.cuts.last ≤ m := Finset.sup_le fun k hk => (s.cuts.bounds k hk).2
      by_contra hne
      obtain ⟨g, hg, hcuts, hw, hn⟩ := separates s.cuts (lt_of_le_of_ne hle hne) _ r.property
      have hP : g ∈ s.connectedP := mem_P.mpr ⟨hg, hcuts, by simpa [h] using hw⟩
      rw [he] at hP
      exact hn (by simpa [flip, h] using (mem_P.mp hP).2.2)
  · rintro (h | h)
    · have he : s.flip = s := by cases s; simp_all [flip]
      rw [he]
    · rw [(erase s h).1, (erase s.flip h).1]
      rfl

end StandardFlag

/-- Standardness, reflection on the two wings, and exactly when the wing is redundant. -/
theorem standardFlagStatement : StandardFlagStatement := by
  intro F _ _ m d s
  obtain ⟨hB, hT⟩ := s.standard
  obtain ⟨hP, hM⟩ := s.conj_flags
  refine ⟨?_, s.comparable, hB, hT, hP, hM, s.criterion, s.erase⟩
  rintro _ (⟨k, hk, rfl⟩ | ⟨r, _, rfl⟩)
  · exact ((flagStatement F m d).1 k (s.cuts.bounds k hk).2).2.1
  · exact ((flagStatement F m d).2.2 _ r.property).2.1

end Langlands.Endoscopy.EvenOrthogonal
