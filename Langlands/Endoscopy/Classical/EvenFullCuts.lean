import Langlands.Endoscopy.Classical.EvenFullLevi
import Langlands.Endoscopy.Classical.EvenOrthogonalBinaryParabolicProof

/-! # Single cuts and the two terminal flags of full even orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open EpsilonHermitianForm

variable {F : Type*} [Field F] {m : ℕ} {d : Fˣ}

/-- The nonzero cuts in Appendix C.1, with the split terminal flags kept distinct. -/
inductive FullCut (m : ℕ) (d : Fˣ) where
  | common (k : ℕ) (pos : 0 < k) (le : k ≤ m)
  | terminal (r : {r : F // r ^ 2 = d.val}) (pos : 0 < m)

namespace FullCut

def single (k : ℕ) (hp : 0 < k) (hk : k ≤ m) : Cuts m :=
  ⟨{k}, by simpa using And.intro hp hk⟩

def empty (m : ℕ) : Cuts m := ⟨∅, by simp⟩

def std : FullCut m d → StandardFlag m d
  | common k hp hk => ⟨single k hp hk, none⟩
  | terminal r _ => ⟨empty m, some r⟩

def size : FullCut m d → ℕ
  | common k _ _ => k
  | terminal _ _ => m + 1

theorem size_pos (i : FullCut m d) : 0 < i.size := by
  cases i with
  | common k hp _ => exact hp
  | terminal _ _ => exact Nat.succ_pos _

theorem rank_pos (i : FullCut m d) : 0 < m := by
  cases i with
  | common k hp hk => exact hp.trans_le hk
  | terminal _ hp => exact hp

@[simp] theorem last_empty : (empty m).last = 0 := by simp [empty, Cuts.last]
@[simp] theorem last_single {k : ℕ} (hp : 0 < k) (hk : k ≤ m) :
    (single k hp hk).last = k := by simp [single, Cuts.last]

/-- Exactly the positive indices up to the Witt index when the dimension is at least four. -/
theorem size_range (hm : 0 < m) (k : ℕ) :
    (∃ i : FullCut m d, i.size = k) ↔
      0 < k ∧ (k ≤ m ∨ k = m+1 ∧ IsSquare d.val) := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i.size_pos, ?_⟩
    cases i with
    | common _ _ hk => exact .inl hk
    | terminal r _ => exact .inr ⟨rfl, r.val, by rw [← sq, r.property]⟩
  · rintro ⟨hp,hk|⟨rfl,r,hr⟩⟩
    · exact ⟨.common k hp hk, rfl⟩
    · exact ⟨.terminal ⟨r, by rw [sq, ← hr]⟩ hm, rfl⟩

variable [CharZero F]

omit [CharZero F] in
private theorem connected_single {k : ℕ} (hp : 0 < k) (hk : k ≤ m) :
    (std (d := d) (.common k hp hk)).connectedP =
      special m d ⊓ (form m d).siegelParabolic (flag m F k) := by
  ext g
  simp [std, single, StandardFlag.connectedP, StandardFlag.spaces]

theorem common_eq {k : ℕ} (hp : 0 < k) (hk : k ≤ m) :
    (std (d := d) (.common k hp hk)).parabolic =
      (form m d).siegelParabolic (flag m F k) := by
  let s := std (d := d) (.common k hp hk)
  obtain ⟨-, hs, -, hs', -⟩ := parabolicComponentStatement F m d s
  have h := (hs' (hs.mpr (.inl rfl))).2.1
  have he := ((flagStatement F m d).1 k hk).2.2
  ext g
  rw [h.2.2, connected_single]
  constructor
  · rintro (⟨-,hg⟩|⟨y,⟨-,hy⟩,rfl⟩)
    · exact hg
    · exact mul_mem hy he
  · intro hg
    by_cases h0 : g ∈ special m d
    · exact .inl ⟨h0,hg⟩
    obtain ⟨y,rfl⟩ := ((component_decomposition F m d).2.2.1 g).2.2.2.mp
      (((component_decomposition F m d).2.2.1 g).2.2.1.mp h0)
    exact .inr ⟨y.val,⟨y.property, (mul_mem_cancel_right he).mp hg⟩,rfl⟩

theorem terminal_eq (r : {r : F // r ^ 2 = d.val}) (hm : 0 < m) :
    (std (d := d) (.terminal r hm)).parabolic = (std (d := d) (.terminal r hm)).connectedP := by
  let s := std (d := d) (.terminal r hm)
  obtain ⟨-, hs, -, -, hu⟩ := parabolicComponentStatement F m d s
  exact (hu (fun h => (hs.mp h).elim (by simp [s,std])
    (by simp [s,std,hm.ne]))).1

theorem terminal_flip (r : {r : F // r ^ 2 = d.val}) (hm : 0 < m) :
    let s := std (d := d) (.terminal r hm)
    s.connectedP.map (MulAut.conj (epsilon m d)).toMonoidHom = s.flip.connectedP ∧
    s.connectedP ≠ s.flip.connectedP := by
  intro s
  obtain ⟨-, -, -, -, he, -, hd, -⟩ := standardFlagStatement F m d s
  exact ⟨he, fun h => (hd.mp h).elim (by simp [s,std]) (by simp [s,std,hm.ne])⟩

/-- For the last common cut the connected parabolic lies strictly below each split wing. -/
theorem last_lt_terminal (r : {r : F // r ^ 2 = d.val}) (hm : 0 < m) :
    (std (d := d) (.common m hm le_rfl)).connectedP <
      (std (d := d) (.terminal r hm)).connectedP := by
  let s := std (d := d) (.common m hm le_rfl)
  let t := std (d := d) (.terminal r hm)
  let w : StandardFlag m d := ⟨single m hm le_rfl, some r⟩
  have he : w.connectedP = s.connectedP :=
    ((standardFlagStatement F m d w).2.2.2.2.2.2.2 (last_single hm le_rfl)).1
  refine lt_of_le_of_ne ?_ ?_
  · rw [← he]
    exact inf_le_inf_left _ (le_iInf₂ fun V hV => iInf₂_le V (show V ∈ w.spaces by
      rcases hV with ⟨k,hk,rfl⟩|hh
      · simp [std,empty] at hk
      · exact .inr hh))
  · intro h
    have hfix : s.connectedP.map (MulAut.conj (epsilon m d)).toMonoidHom = s.connectedP :=
      (standardFlagStatement F m d s).2.2.2.2.1
    rw [h] at hfix
    exact (terminal_flip r hm).2 (hfix.symm.trans (terminal_flip r hm).1)

private theorem le_common (s : StandardFlag m d) {k : ℕ} (h : k ∈ s.cuts.ends) :
    s.parabolic ≤ (std (d := d) (.common k (s.cuts.bounds k h).1 (s.cuts.bounds k h).2)).parabolic := by
  have hl : s.connectedP ≤ (form m d).siegelParabolic (flag m F k) :=
    inf_le_right.trans (iInf₂_le _ (.inl ⟨k,h,rfl⟩))
  rw [common_eq]
  obtain ⟨-, -, -, hs, hu⟩ := parabolicComponentStatement F m d s
  by_cases hst : s.Stable
  · intro g hg
    rcases ((hs hst).2.1.2.2 g).mp hg with hg|⟨y,hy,rfl⟩
    · exact hl hg
    · exact mul_mem (hl hy) ((flagStatement F m d).1 k (s.cuts.bounds k h).2).2.2
  · rwa [(hu hst).1]

theorem exists_above (s : StandardFlag m d) (hp : s.parabolic ≠ ⊤) :
    ∃ i : FullCut m d, s.parabolic ≤ i.std.parabolic := by
  rcases Finset.eq_empty_or_nonempty s.cuts.ends with he|⟨k,hk⟩
  · cases m with
    | zero => exact (hp (binaryParabolic F d s).2.2.2.2.2.2.1).elim
    | succ m =>
      rcases s with ⟨⟨ends,b⟩,w⟩
      change ends = ∅ at he
      subst ends
      cases w with
      | some r => exact ⟨.terminal r (Nat.succ_pos _),le_rfl⟩
      | none =>
        let s : StandardFlag (m+1) d := ⟨empty _,none⟩
        have hc : s.connectedP = special (m+1) d := by
          simp [s,empty,StandardFlag.connectedP,StandardFlag.spaces]
        obtain ⟨-,hs,-,hs',-⟩ := parabolicComponentStatement F (m+1) d s
        have ht := (hs' (hs.mpr (.inl rfl))).2.1
        apply False.elim
        apply hp
        apply top_unique
        intro g _
        change g ∈ s.parabolic
        rw [ht.2.2,hc]
        by_cases hg : g ∈ special (m+1) d
        · exact .inl hg
        obtain ⟨y,hy⟩ := ((component_decomposition F (m+1) d).2.2.1 g).2.2.2.mp
          (((component_decomposition F (m+1) d).2.2.1 g).2.2.1.mp hg)
        exact .inr ⟨y.val,y.property,hy⟩
  · exact ⟨_, le_common s hk⟩

omit [CharZero F] in
private theorem vanishes {k : ℕ} {x : Space m F} (hx : x ∈ flag m F k) (t : Index m)
    (ht : ∀ i : Fin m, i.val < k → t ≠ .inl (some i)) : x t = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,hi,rfl⟩ := hy; exact Pi.single_eq_of_ne (ht i hi) _
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

omit [CharZero F] in
private theorem preserves {g : full m d} {k : ℕ}
    (hg : ∀ i : Fin m, i.val < k → g.val (Pi.single (.inl (some i)) 1) ∈ flag m F k) :
    g ∈ (form m d).siegelParabolic (flag m F k) := by
  apply mem_siegelParabolic_of_le
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,hi,rfl⟩ := hy; exact hg i hi
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [CharZero F] in
private theorem moves_larger {k l : ℕ} (h : k < l) (hl : l ≤ m) :
    ¬ (form m d).siegelParabolic (flag m F k) ≤ (form m d).siegelParabolic (flag m F l) := by
  let j : Fin m := ⟨k, h.trans_le hl⟩
  let p : Index m → Index m
    | .inl (some i) => if i = j then .inr (some i) else .inl (some i)
    | .inr (some i) => if i = j then .inl (some i) else .inr (some i)
    | t => t
  have hp : Function.Involutive p := by
    rintro ((_ | i) | (_ | i)) <;> try rfl
    all_goals by_cases h : i = j <;> simp [p,h]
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
    unfold pairing
    congr 1
    exact Finset.sum_congr rfl fun i _ => by by_cases hij : i = j <;> simp [p,hij,add_comm]
  let g : full m d := ⟨e,he⟩
  have hg : g ∈ (form m d).siegelParabolic (flag m F k) := by
    apply preserves
    intro i hi
    have hij : i ≠ j := ne_of_lt (show i < j from hi)
    have heq : g.val (Pi.single (.inl (some i)) 1) = Pi.single (.inl (some i)) 1 := by
      funext t
      change (Pi.single (.inl (some i)) (1 : F) : Space m F) (p t) = _
      have hy : p t = .inl (some i) ↔ t = .inl (some i) := by
        rw [hp.eq_iff]; simp [p, hij]
      simp only [Pi.single_apply,hy]
    rw [heq]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  intro hi
  have hv := apply_mem_of_mem_siegelParabolic (hi hg)
    (show Pi.single (.inl (some j)) (1 : F) ∈ flag m F l from Submodule.subset_span ⟨j,h,rfl⟩)
  have hn := vanishes hv (.inr (some j)) (by simp)
  change (Pi.single (.inl (some j)) (1 : F) : Space m F) (p (.inr (some j))) = 0 at hn
  simp [p] at hn

omit [CharZero F] in
private theorem moves_smaller {k l : ℕ} (h : l < k) (hl : 0 < l) (hk : k ≤ m) :
    ¬ (form m d).siegelParabolic (flag m F k) ≤ (form m d).siegelParabolic (flag m F l) := by
  let i : Fin m := ⟨0,hl.trans (h.trans_le hk)⟩
  let j : Fin m := ⟨l,h.trans_le hk⟩
  let a := Equiv.swap i j
  let p : Index m → Index m := Sum.map (Option.map a) (Option.map a)
  have hp : Function.Involutive p := by
    rintro ((_ | t) | (_ | t)) <;> simp [p,a]
  let e : Space m F ≃ₗ[F] Space m F :=
    { toFun := fun v => v ∘ p
      invFun := fun v => v ∘ p
      left_inv := fun v => funext fun t => congrArg v (hp t)
      right_inv := fun v => funext fun t => congrArg v (hp t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : e ∈ full m d := by
    intro v w
    change pairing m d (v ∘ p) (w ∘ p) = pairing m d v w
    unfold pairing
    congr 1
    exact Equiv.sum_comp a (fun t => v (.inl (some t)) * w (.inr (some t)) +
      v (.inr (some t)) * w (.inl (some t)))
  let g : full m d := ⟨e,he⟩
  have hg : g ∈ (form m d).siegelParabolic (flag m F k) := by
    apply preserves
    intro t ht
    have heq : g.val (Pi.single (.inl (some t)) 1) = Pi.single (.inl (some (a t))) 1 := by
      funext y
      change (Pi.single (.inl (some t)) (1 : F) : Space m F) (p y) = _
      have hy : p y = .inl (some t) ↔ y = .inl (some (a t)) := hp.eq_iff
      simp [Pi.single_apply, hy]
    rw [heq]
    have hb : (a t).val < k := by
      rw [show a = Equiv.swap i j from rfl, Equiv.swap_apply_def]
      split_ifs <;> first | exact h | exact hl.trans h | exact ht
    exact Submodule.subset_span ⟨a t,hb,rfl⟩
  intro hi
  have hv := apply_mem_of_mem_siegelParabolic (hi hg)
    (show Pi.single (.inl (some i)) (1 : F) ∈ flag m F l from Submodule.subset_span ⟨i,hl,rfl⟩)
  have hn := vanishes hv (.inl (some j)) (by
    intro t ht
    simp [ne_of_gt (show t < j from ht)])
  change (Pi.single (.inl (some i)) (1 : F) : Space m F) (p (.inl (some j))) = 0 at hn
  simp [p,a] at hn

private theorem terminal_not_le (r : {r : F // r ^ 2 = d.val}) (hm : 0 < m) {k : ℕ}
    (hp : 0 < k) (hk : k ≤ m) :
    ¬ (std (d := d) (.terminal r hm)).parabolic ≤
      (std (d := d) (.common k hp hk)).parabolic := by
  rw [terminal_eq, common_eq]
  let c := empty m
  obtain ⟨i,hi⟩ := Wing.pos_surj c 0 (Nat.zero_le m)
  obtain ⟨j,hj⟩ := Wing.pos_surj c m le_rfl
  have hij : i.1 = j.1 := by
    apply Subtype.ext
    have he (t : Wing.I c) : t.1.val = m + 1 := by
      have ht := t.1.property
      change t.1.val ∈ insert (m+1) (∅ : Finset ℕ) at ht
      exact (Finset.mem_insert.mp ht).resolve_right (Finset.notMem_empty _)
    exact (he i).trans (he j).symm
  intro h
  have hv : Wing.basis c r (.inl i) ∈ flag m F k := by
    simp only [Wing.basis_eq, Wing.axis, Sum.elim_inl, hi, Cuts.leftAxis, dite_eq_left hm]
    exact Submodule.subset_span ⟨⟨0,hm⟩,hp,rfl⟩
  have hy := apply_mem_of_mem_siegelParabolic (h (Wing.swap_mem c r i j hij)) hv
  rw [Wing.swap_left] at hy
  have hn := vanishes hy (.inl none) (by simp)
  simp [Wing.basis_eq,Wing.axis,hj,Cuts.leftAxis] at hn

private theorem eps_out : epsilon m d ∉ special m d := by
  intro h
  have he : det m d (epsilon m d) = 1 := h
  rw [det_epsilon] at he
  have hn : (-1 : F) = 1 := congrArg Units.val he
  exact two_ne_zero (α := F) (by linear_combination -hn)

theorem proper (i : FullCut m d) : i.std.parabolic ≠ ⊤ := by
  cases i with
  | common k hp hk =>
    rw [common_eq]
    intro h
    exact moves_larger (d := d) hp hk (h ▸ le_top)
  | terminal r hm =>
    rw [terminal_eq]
    intro h
    have ht : epsilon m d ∈ (std (d := d) (.terminal r hm)).connectedP := h.symm ▸ Subgroup.mem_top _
    exact eps_out ht.1

private theorem terminal_inj (r t : {r : F // r ^ 2 = d.val}) (hm : 0 < m)
    (h : (std (d := d) (.terminal r hm)).connectedP ≤
      (std (d := d) (.terminal t hm)).connectedP) : r = t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (r.property.trans t.property.symm) with he | he
  · exact Subtype.ext he
  let s := std (d := d) (.terminal r hm)
  let u := std (d := d) (.terminal t hm)
  have hf : s.flip = u := by
    have ht : (⟨-r.val, by rw [neg_sq,r.property]⟩ : {x : F // x^2 = d.val}) = t :=
      Subtype.ext (by change -r.val = t.val; rw [he,neg_neg])
    simp [s,u,std,StandardFlag.flip,ht]
  have hg : u.flip = s := by
    have ht : (⟨-t.val, by rw [neg_sq,t.property]⟩ : {x : F // x^2 = d.val}) = r :=
      Subtype.ext he.symm
    simp [s,u,std,StandardFlag.flip,ht]
  have h' : s.flip.connectedP ≤ u.flip.connectedP := by
    rw [← (terminal_flip r hm).1, ← (terminal_flip t hm).1]
    exact Subgroup.map_mono h
  rw [hg] at h'
  exact ((terminal_flip r hm).2 (le_antisymm (hf.symm ▸ (show s.connectedP ≤ u.connectedP from h)) h')).elim

/-- No two of these full parabolics are comparable. -/
theorem eq_of_le {i j : FullCut m d} (h : i.std.parabolic ≤ j.std.parabolic) : i = j := by
  cases i with
  | common k hp hk =>
    cases j with
    | common l hq hl =>
      rw [common_eq, common_eq] at h
      rcases lt_trichotomy k l with h'|rfl|h'
      · exact (moves_larger h' hl h).elim
      · rfl
      · exact (moves_smaller h' hq hk h).elim
    | terminal r hm =>
      rw [common_eq, terminal_eq] at h
      exact (eps_out (h ((flagStatement F m d).1 k hk).2.2).1).elim
  | terminal r hm =>
    cases j with
    | common k hp hk => exact (terminal_not_le r hm hp hk h).elim
    | terminal t _ =>
      rw [terminal_eq, terminal_eq] at h
      exact congrArg (fun x => terminal x hm) (terminal_inj r t hm h)

end FullCut
end Langlands.Endoscopy.EvenOrthogonal

namespace Langlands.Endoscopy.ClassicalTits.Even
open EvenOrthogonal (FullCut StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField PadicFull
universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

private local instance : CharZero F.Carrier :=
  charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective

theorem FullLevi.chart_parabolic (s : StandardFlag m d) :
    s.parabolic.map (chart F m d).toMonoidHom = fullP s :=
  ((fullComparison F m d).choose_spec.2.2.2 s).1

theorem fullP_le_iff (s t : StandardFlag m d) : fullP s ≤ fullP t ↔ s.parabolic ≤ t.parabolic := by
  rw [← FullLevi.chart_parabolic, ← FullLevi.chart_parabolic]
  exact Subgroup.map_le_map_iff_of_injective (FullLevi.chart F m d).injective

theorem fullP_top_iff (s : StandardFlag m d) : fullP s = ⊤ ↔ s.parabolic = ⊤ := by
  rw [← FullLevi.chart_parabolic, ← Subgroup.map_top_of_surjective
    (FullLevi.chart F m d).toMonoidHom (FullLevi.chart F m d).surjective]
  exact (Subgroup.map_injective (FullLevi.chart F m d).injective).eq_iff

theorem fullP_binary (s : StandardFlag 0 d) : fullP s = ⊤ :=
  (fullP_top_iff s).mpr (EvenOrthogonal.binaryParabolic F.Carrier d s).2.2.2.2.2.2.1

/-- In the standard system the maximal proper members are precisely the one-step flags. -/
theorem maximal_fullP_iff (P : Subgroup (fullPoints m d)) :
    Maximal (fun Q => Q ∈ Set.range (fullP (m := m) (d := d)) ∧ Q ≠ ⊤) P ↔
      ∃! i : FullCut m d, fullP i.std = P := by
  constructor
  · rintro ⟨⟨⟨s,rfl⟩,hp⟩,hmax⟩
    obtain ⟨i,hi⟩ := FullCut.exists_above s (mt (fullP_top_iff s).mpr hp)
    refine ⟨i, le_antisymm (hmax ⟨⟨i.std,rfl⟩, mt (fullP_top_iff i.std).mp i.proper⟩
      ((fullP_le_iff _ _).mpr hi)) ((fullP_le_iff _ _).mpr hi), ?_⟩
    intro j hj
    exact FullCut.eq_of_le (((fullP_le_iff _ _).mp hj.le).trans hi)
  · rintro ⟨i,rfl,-⟩
    refine ⟨⟨⟨i.std,rfl⟩, mt (fullP_top_iff _).mp i.proper⟩, ?_⟩
    rintro _ ⟨⟨s,rfl⟩,hp⟩ h
    obtain ⟨j,hj⟩ := FullCut.exists_above s (mt (fullP_top_iff s).mpr hp)
    obtain rfl := FullCut.eq_of_le (((fullP_le_iff _ _).mp h).trans hj)
    exact (fullP_le_iff _ _).mpr hj

theorem maximal_cut (i : FullCut m d) :
    Maximal (fun Q => Q ∈ Set.range (fullP (m := m) (d := d)) ∧ Q ≠ ⊤) (fullP i.std) :=
  (maximal_fullP_iff _).mpr ⟨i,rfl,fun _j hj => FullCut.eq_of_le ((fullP_le_iff _ _).mp hj.le)⟩

end Langlands.Endoscopy.ClassicalTits.Even
