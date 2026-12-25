import Langlands.Endoscopy.Tempered.StringFrameStatement
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Splitting off one or two lowest weight strings -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Module
namespace StringFrame

variable {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
  {σ : F →+* F} {B : V →ₛₗ[σ] V →ₗ[F] F} {E H L : End F V} {P : Submodule F V} {m : ℕ}

omit [CharZero F] in
private theorem commute (hel : E * L - L * E = H) (hl : H * L - L * H = -((2 : F) • L))
    (k : ℕ) (x : V) :
    (L ^ (k + 1)) (E x) = E ((L ^ (k + 1)) x) -
      ((k : F) + 1) • (H ((L ^ k) x) + (k : F) • (L ^ k) x) := by
  have h₁ (y : V) : L (E y) = E (L y) - H y := by
    rw [← hel, LinearMap.sub_apply, End.mul_apply, End.mul_apply, sub_sub_cancel]
  have h₂ (y : V) : L (H y) = H (L y) + (2 : F) • L y := by
    have h : H (L y) - L (H y) = -((2 : F) • L y) := DFunLike.congr_fun hl y
    rw [← sub_neg_eq_add, ← h, sub_sub_cancel]
  induction k with
  | zero => simpa using h₁ x
  | succ k ih =>
    rw [pow_succ' L (k + 1), End.mul_apply, ih, map_sub, map_smul, map_add,
      map_smul, h₁, h₂, pow_succ' L k, End.mul_apply, Nat.cast_succ]
    module

private theorem bottom (hel : E * L - L * E = H) (hl : H * L - L * H = -((2 : F) • L))
    (pe : ∀ x ∈ P, E x ∈ P) (hm : ∀ x ∈ P, (L ^ (m+1)) x = 0)
    {v : V} (hv : v ∈ P.map (L ^ m)) : L v = 0 ∧ H v = -(m : F) • v := by
  obtain ⟨x,hx,rfl⟩ := hv
  refine ⟨by rw [← End.mul_apply, ← pow_succ', hm x hx], ?_⟩
  have h := commute hel hl m x
  rw [hm _ (pe x hx), hm _ hx, map_zero, zero_sub, eq_comm, neg_eq_zero] at h
  have hn : (m : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left hn)

omit [CharZero F] in
private theorem string (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    {v : V} (hv : L v = 0 ∧ H v = -(m : F) • v) (k : ℕ) :
    H ((E ^ k) v) = (2 * (k : F) - m) • (E ^ k) v ∧
    L ((E ^ (k + 1)) v) = (((k : F) + 1) * (m - (k : F))) • (E ^ k) v := by
  have h₁ (y : V) : L (E y) = E (L y) - H y := by
    rw [← hel, LinearMap.sub_apply, End.mul_apply, End.mul_apply, sub_sub_cancel]
  have h₂ (y : V) : H (E y) = E (H y) + (2 : F) • E y := by
    have h : H (E y) - E (H y) = (2 : F) • E y := DFunLike.congr_fun he y
    rw [← h, add_sub_cancel]
  induction k with
  | zero => simp [h₁, hv.1, hv.2]
  | succ k ih =>
    have h : H ((E ^ (k + 1)) v) = (2 * ((k+1 : ℕ) : F) - m) • (E ^ (k+1)) v := by
      rw [pow_succ', End.mul_apply, h₂, ih.1, map_smul, Nat.cast_succ]
      module
    refine ⟨h, ?_⟩
    rw [pow_succ' E (k+1), End.mul_apply, h₁, ih.2, h, map_smul, pow_succ' E k,
      End.mul_apply, Nat.cast_succ]
    module

private theorem endpoint (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    (hn : IsNilpotent E) {v : V} (hv : L v = 0 ∧ H v = -(m : F) • v) :
    (E ^ (m+1)) v = 0 ∧ (v ≠ 0 → (L ^ m) ((E ^ m) v) ≠ 0) := by
  have c (k : ℕ) (hk : k ≠ m) : ((k : F) + 1) * (m - (k : F)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
      (sub_ne_zero.mpr (by exact_mod_cast hk.symm))
  constructor
  · obtain ⟨n,hn⟩ := hn
    have step (k : ℕ) : (E ^ (m+1+k)) v = 0 → (E ^ (m+1)) v = 0 := by
      induction k with
      | zero => exact id
      | succ k ih =>
        intro h
        have hh := (string hel he hv (m+1+k)).2
        rw [Nat.add_assoc (m+1) k 1, h, map_zero, eq_comm] at hh
        exact ih ((smul_eq_zero.mp hh).resolve_left (c _ (by omega)))
    apply step n
    rw [pow_add, hn, mul_zero]
    rfl
  · intro h
    suffices ∀ k ≤ m, (L ^ k) ((E ^ k) v) ≠ 0 from this m le_rfl
    intro k hk
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ L, End.mul_apply, (string hel he hv k).2, map_smul]
      exact smul_ne_zero (c k (by omega)) (ih (by omega))

variable {A : Set F}

omit [CharZero F] in
private theorem seeds (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (W : Submodule F V) (C : V →ₛₗ[σ] V →ₗ[F] F)
    (har : ∀ x, C x x ≠ 0 → ∃ t : F, t ≠ 0 ∧ σ t * (t * C x x) ∈ A)
    (hc : ∃ v ∈ W, ∃ w ∈ W, C v w ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → V) (d : ι → ι),
      (∀ i, v i ∈ W) ∧ (∀ i j, C (v i) (v j) ∈ A) ∧
      ∀ i j, C (v i) (v (d j)) ≠ 0 ↔ i = j := by
  by_cases h : ∃ v ∈ W, C v v ≠ 0
  · obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨t,ht,ht'⟩ := har _ hx'
    refine ⟨Unit,inferInstance,inferInstance,fun _ => t • x,id,
      fun _ => W.smul_mem t hx,fun _ _ => ?_,fun i j => ?_⟩
    · rw [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul]
      exact ht'
    · rw [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul]
      exact iff_of_true (mul_ne_zero ((map_ne_zero σ).mpr ht) (mul_ne_zero ht hx'))
        (Subsingleton.elim i j)
  push Not at h
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  let z := (C x y)⁻¹ • y
  have hz := W.smul_mem (C x y)⁻¹ hy
  have h₁ : C x z = 1 := by
    unfold z
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxy]
  have h₂ : C z x = -1 := by
    have hh := h (x + z) (W.add_mem hx hz)
    rw [LinearMap.map_add₂, map_add, map_add, h _ hx, h _ hz,
      h₁, zero_add, add_zero] at hh
    exact eq_neg_of_add_eq_zero_right hh
  refine ⟨Bool,inferInstance,inferInstance,(fun i => if i then z else x),Bool.not,
    ?_,?_,?_⟩
  · intro i
    cases i
    · exact hx
    · exact hz
  · intro i j
    cases i <;> cases j <;> simp [h _ hx, h z hz, h₁, h₂, ha, ha', han _ ha']
  · intro i j
    cases i <;> cases j <;> simp [h _ hx, h z hz, h₁, h₂]

omit [CharZero F] in
private theorem move {T : End F V} (ht : ∀ x y, B (T x) y = -B x (T y))
    (i j : ℕ) (v w : V) :
    B ((T ^ i) v) ((T ^ j) w) = (-1 : F) ^ i * B v ((T ^ (i+j)) w) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' T i, End.mul_apply, ht, ← End.mul_apply, ← pow_succ', ih,
      Nat.succ_add, Nat.add_succ, pow_succ]
    ring

private theorem pairing (be : ∀ x y, B (E x) y = -B x (E y))
    (bh : ∀ x y, B (H x) y = -B x (H y))
    (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    {v w : V} (hv : L v = 0 ∧ H v = -(m : F) • v) (hw : L w = 0 ∧ H w = -(m : F) • w)
    (i j : ℕ) :
    B ((E ^ i) v) ((E ^ j) w) =
      if i+j = m then (-1 : F)^i * B v ((E ^ m) w) else 0 := by
  split_ifs with h
  · rw [move be, h]
  have hs := bh ((E ^ i) v) ((E ^ j) w)
  rw [(string hel he hv i).1, (string hel he hw j).1, LinearMap.map_smulₛₗ₂,
    map_sub, map_mul, map_ofNat, map_natCast, map_natCast, map_smul, smul_eq_mul,
    smul_eq_mul, ← add_eq_zero_iff_eq_neg, ← add_mul] at hs
  apply (mul_eq_zero.mp hs).resolve_left
  rw [show (2 * (i : F) - m + (2 * j - m)) = 2 * ((i : F) + j - m) by ring]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast h))

omit [CharZero F] in
private theorem dual {ι : Type} [Fintype ι] (br : B.IsRefl) (u : ι → V) (d : ι → ι)
    (hd : ∀ i j, B (u i) (u (d j)) ≠ 0 ↔ i = j) :
    IsCompl (Submodule.span F (Set.range u))
      (Submodule.orthogonalBilin B (Submodule.span F (Set.range u))) := by
  classical
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro x hx hx'
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have hf (j : ι) : f j = 0 := by
      have h := br.eq_iff.mp (hx' (u (d j)) (Submodule.subset_span (Set.mem_range_self _)))
      rw [LinearMap.map_sum₂, Finset.sum_eq_single j, LinearMap.map_smulₛₗ₂, smul_eq_mul] at h
      · exact (map_eq_zero σ).mp ((mul_eq_zero.mp h).resolve_right ((hd j j).mpr rfl))
      · intro i _ hi
        rw [LinearMap.map_smulₛₗ₂, not_ne_iff.mp (mt (hd i j).mp hi), smul_zero]
      · simp
    simp [hf]
  · apply top_unique
    intro x _
    let w := ∑ j, (B (u j) x / B (u j) (u (d j))) • u (d j)
    refine Submodule.mem_sup.mpr ⟨w,?_,x-w,?_,by rw [add_comm, sub_add_cancel]⟩
    · exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    rw [Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨j,rfl⟩
    unfold w
    rw [map_sub, map_sum, Finset.sum_eq_single j, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ ((hd j j).mpr rfl), sub_self]
    · intro i _ hi
      rw [map_smul, not_ne_iff.mp (mt (hd j i).mp (Ne.symm hi)), smul_zero]
    · simp

omit [CharZero F] in
private theorem powers {T : End F V} (pt : ∀ x ∈ P, T x ∈ P) (k : ℕ) {x : V} (hx : x ∈ P) :
    (T ^ k) x ∈ P := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ', End.mul_apply]; exact pt _ ih

omit [CharZero F] in
private theorem exponent (hn : IsNilpotent L) (hp : P ≠ ⊥) :
    ∃ m : ℕ, (∀ x ∈ P, (L ^ (m+1)) x = 0) ∧ ∃ v ∈ P.map (L ^ m), v ≠ 0 := by
  classical
  obtain ⟨k,hk⟩ := hn
  have hex : ∃ i : ℕ, ∀ x ∈ P, (L ^ i) x = 0 := ⟨k,fun x _ => by rw [hk]; rfl⟩
  have hs := Nat.find_spec hex
  have hm (j : ℕ) := Nat.find_min (m := j) hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hs
    exact False.elim (hp (eq_bot_iff.mpr fun x hx => hs x hx))
  | succ m =>
    rw [h] at hs hm
    refine ⟨m,hs,?_⟩
    have h' := hm m (Nat.lt_succ_self _)
    push Not at h'
    obtain ⟨x,hx,hx'⟩ := h'
    exact ⟨_,⟨x,hx,rfl⟩,hx'⟩

private theorem choose (bl : ∀ x y, B (L x) y = -B x (L y))
    (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    (hl : H * L - L * H = -((2 : F) • L)) (hn : IsNilpotent E)
    (pe : ∀ x ∈ P, E x ∈ P) (pl : ∀ x ∈ P, L x ∈ P)
    (pd : Disjoint P (Submodule.orthogonalBilin B P)) (hm : ∀ x ∈ P, (L ^ (m+1)) x = 0)
    (h : ∃ v ∈ P.map (L ^ m), v ≠ 0) :
    ∃ v ∈ P.map (L ^ m), ∃ w ∈ P.map (L ^ m), B v ((E ^ m) w) ≠ 0 := by
  obtain ⟨w,hw,hw'⟩ := h
  have hwP : w ∈ P := by
    obtain ⟨x,hx,rfl⟩ := hw
    exact powers pl m hx
  have hne := (endpoint hel he hn (bottom hel hl pe hm hw)).2 hw'
  have hno : (L ^ m) ((E ^ m) w) ∉ Submodule.orthogonalBilin B P :=
    fun hh => hne (Submodule.disjoint_def.mp pd _ (powers pl m (powers pe m hwP)) hh)
  rw [Submodule.mem_orthogonalBilin] at hno
  push Not at hno
  obtain ⟨x,hx,hx'⟩ := hno
  refine ⟨_,⟨x,hx,rfl⟩,w,hw,?_⟩
  have ht := move bl m 0 x ((E ^ m) w)
  rw [pow_zero, End.one_apply, Nat.add_zero] at ht
  rw [ht]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hx'

omit [CharZero F] in
private theorem stable {ι : Type} (u : ι → V) (T : End F V)
    (h : ∀ i, T (u i) ∈ Submodule.span F (Set.range u)) :
    ∀ x ∈ Submodule.span F (Set.range u), T x ∈ Submodule.span F (Set.range u) := by
  suffices Submodule.span F (Set.range u) ≤ (Submodule.span F (Set.range u)).comap T from
    fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

private theorem block (br : B.IsRefl) (be : ∀ x y, B (E x) y = -B x (E y))
    (bh : ∀ x y, B (H x) y = -B x (H y)) (bl : ∀ x y, B (L x) y = -B x (L y))
    (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    (hl : H * L - L * H = -((2 : F) • L)) (hn : IsNilpotent E) (hn' : IsNilpotent L)
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ m : ℕ, ∀ x, B x ((E ^ m) x) ≠ 0 →
      ∃ t : F, t ≠ 0 ∧ σ t * (t * B x ((E ^ m) x)) ∈ A)
    (pe : ∀ x ∈ P, E x ∈ P) (pl : ∀ x ∈ P, L x ∈ P)
    (pd : Disjoint P (Submodule.orthogonalBilin B P)) (hp : P ≠ ⊥) :
    ∃ S : Set V, let U := Submodule.span F S
      U ≤ P ∧ U ≠ ⊥ ∧ IsCompl U (Submodule.orthogonalBilin B U) ∧
      (∀ x ∈ U, E x ∈ U) ∧ (∀ x ∈ U, L x ∈ U) ∧
      ∀ x ∈ S, ∀ y ∈ S, B x y ∈ A ∧ B x (E y) ∈ A := by
  obtain ⟨m,hm,h⟩ := exponent hn' hp
  let C := B.compl₂ (E ^ m)
  obtain ⟨ι,fi,ne,v,d,hv,hc,hd⟩ :=
    seeds ha ha' han _ C (har m) (choose bl hel he hl hn pe pl pd hm h)
  have hv' (i : ι) := bottom hel hl pe hm (hv i)
  let u (i : ι × Fin (m+1)) := (E ^ i.2.val) (v i.1)
  let U := Submodule.span F (Set.range u)
  have hu (i : ι × Fin (m+1)) : u i ∈ U := Submodule.subset_span (Set.mem_range_self _)
  let δ (i : ι × Fin (m+1)) : ι × Fin (m+1) := (d i.1,⟨m - i.2.val,by omega⟩)
  have hd' (i j : ι × Fin (m+1)) : B (u i) (u (δ j)) ≠ 0 ↔ i = j := by
    change B ((E ^ i.2.val) (v i.1)) ((E ^ (m - j.2.val)) (v (d j.1))) ≠ 0 ↔ i = j
    rw [pairing be bh hel he (hv' _) (hv' _)]
    have hiff : i.2.val + (m - j.2.val) = m ↔ i.2 = j.2 := by
      rw [Fin.ext_iff]
      omega
    have hh : B (v i.1) ((E ^ m) (v (d j.1))) ≠ 0 ↔ i.1 = j.1 := hd _ _
    split_ifs with h'
    · rw [mul_ne_zero_iff, hh, Prod.ext_iff]
      simp [hiff.mp h']
    · rw [Prod.ext_iff]
      simp [mt hiff.mpr h']
  refine ⟨Set.range u,?_,?_,dual br u δ hd',stable u E ?_,stable u L ?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply powers pe
    obtain ⟨x,hx,hx'⟩ := hv i.1
    rw [← hx']
    exact powers pl m hx
  · intro hbot
    let i : ι × Fin (m+1) := (Classical.choice ne,0)
    have hz : u i = 0 := (Submodule.mem_bot F).mp (hbot ▸ hu i)
    exact (hd' i i).mpr rfl (by rw [hz]; simp)
  · intro i
    change E ((E ^ i.2.val) (v i.1)) ∈ U
    rw [← End.mul_apply, ← pow_succ']
    by_cases hh : i.2.val = m
    · rw [hh, (endpoint hel he hn (hv' _)).1]
      exact U.zero_mem
    exact hu (i.1,⟨i.2.val+1,by omega⟩)
  · rintro ⟨i,⟨k,hk⟩⟩
    change L ((E ^ k) (v i)) ∈ U
    cases k with
    | zero =>
      rw [pow_zero, End.one_apply, (hv' _).1]
      exact U.zero_mem
    | succ k =>
      rw [(string hel he (hv' _) k).2]
      exact U.smul_mem _ (hu (i,⟨k,by omega⟩))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have all (k : ℕ) : B (u i) ((E ^ k) (v j.1)) ∈ A := by
      unfold u
      rw [pairing be bh hel he (hv' _) (hv' _)]
      split_ifs
      · suffices ∀ r : ℕ, (-1 : F)^r * C (v i.1) (v j.1) ∈ A from this _
        intro r
        induction r with
        | zero => simpa using hc i.1 j.1
        | succ r ih =>
          rw [pow_succ', mul_assoc, neg_one_mul]
          exact han _ ih
      · exact ha
    refine ⟨all _,?_⟩
    change B (u i) (E ((E ^ j.2.val) (v j.1))) ∈ A
    rw [← End.mul_apply, ← pow_succ']
    exact all _

omit [CharZero F] in
private theorem invariant {T : End F V} {U : Submodule F V}
    (bt : ∀ x y, B (T x) y = -B x (T y))
    (ut : ∀ x ∈ U, T x ∈ U) (pt : ∀ x ∈ P, T x ∈ P) :
    ∀ x ∈ Submodule.orthogonalBilin B U ⊓ P, T x ∈ Submodule.orthogonalBilin B U ⊓ P := by
  intro x hx
  refine ⟨fun y hy => ?_,pt _ hx.2⟩
  have h : B (T y) x = 0 := hx.1 _ (ut y hy)
  rwa [bt, neg_eq_zero] at h

variable [FiniteDimensional F V]

private theorem span (br : B.IsRefl) (be : ∀ x y, B (E x) y = -B x (E y))
    (bh : ∀ x y, B (H x) y = -B x (H y)) (bl : ∀ x y, B (L x) y = -B x (L y))
    (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    (hl : H * L - L * H = -((2 : F) • L)) (hn : IsNilpotent E) (hn' : IsNilpotent L)
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ m : ℕ, ∀ x, B x ((E ^ m) x) ≠ 0 →
      ∃ t : F, t ≠ 0 ∧ σ t * (t * B x ((E ^ m) x)) ∈ A)
    (pe : ∀ x ∈ P, E x ∈ P) (pl : ∀ x ∈ P, L x ∈ P)
    (pd : Disjoint P (Submodule.orthogonalBilin B P)) :
    ∃ S : Set V, Submodule.span F S = P ∧
      ∀ x ∈ S, ∀ y ∈ S, B x y ∈ A ∧ B x (E y) ∈ A := by
  induction P using (measure (fun W : Submodule F V => finrank F W)).wf.induction with
  | h P ih =>
    by_cases hp : P = ⊥
    · exact ⟨∅,by simp [hp],by simp⟩
    obtain ⟨s,up,hnz,ud,ue,ul,hs⟩ := block br be bh bl hel he hl hn hn' ha ha' han har pe pl pd hp
    let U := Submodule.span F s
    let Q := Submodule.orthogonalBilin B U ⊓ P
    have hsup : U ⊔ Q = P := by
      rw [show Q = Submodule.orthogonalBilin B U ⊓ P from rfl, ← sup_inf_assoc_of_le _ up,
        ud.sup_eq_top,
        top_inf_eq]
    have qlt : Q < P := by
      refine lt_of_le_not_ge inf_le_right fun hle => hnz ?_
      exact (disjoint_self.mp (ud.disjoint.mono_right (up.trans (hle.trans inf_le_left))))
    have qd : Disjoint Q (Submodule.orthogonalBilin B Q) := by
      apply Submodule.disjoint_def.mpr
      intro x hx hx'
      apply Submodule.disjoint_def.mp pd _ hx.2
      intro y hy
      rw [← hsup] at hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
      rw [LinearMap.map_add₂,hx.1 u hu,hx' v hv,add_zero]
    have qe : ∀ x ∈ Q, E x ∈ Q := invariant be ue pe
    obtain ⟨t,ht,ht'⟩ := ih Q (Submodule.finrank_lt_finrank_of_lt qlt) qe (invariant bl ul pl) qd
    have st (x : V) (hx : x ∈ s) : x ∈ U := Submodule.subset_span hx
    have tt (x : V) (hx : x ∈ t) : x ∈ Q := ht ▸ Submodule.subset_span hx
    refine ⟨s ∪ t,by rw [Submodule.span_union,ht]; exact hsup,?_⟩
    rintro x (hx|hx) y (hy|hy)
    · exact hs x hx y hy
    · rw [(tt y hy).1 _ (st x hx), (qe y (tt y hy)).1 _ (st x hx)]
      exact ⟨ha,ha⟩
    · rw [br.eq_iff.mp ((tt x hx).1 _ (st y hy)), br.eq_iff.mp ((tt x hx).1 _ (ue y (st y hy)))]
      exact ⟨ha,ha⟩
    · exact ht' x hx y hy

/-- The same basis construction for a form semilinear in the first variable.
Only the nonzero values `B x ((E ^ m) x)` need a normalization. -/
theorem sesqui (br : B.IsRefl) (bd : ∀ x, (∀ y, B y x = 0) → x = 0)
    (be : ∀ x y, B (E x) y = -B x (E y)) (bh : ∀ x y, B (H x) y = -B x (H y))
    (bl : ∀ x y, B (L x) y = -B x (L y))
    (hel : E * L - L * E = H) (he : H * E - E * H = (2 : F) • E)
    (hl : H * L - L * H = -((2 : F) • L)) (hn : IsNilpotent E) (hn' : IsNilpotent L)
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ m : ℕ, ∀ x, B x ((E ^ m) x) ≠ 0 →
      ∃ t : F, t ≠ 0 ∧ σ t * (t * B x ((E ^ m) x)) ∈ A) :
    ∃ v : Basis (Fin (finrank F V)) F V, ∀ i j,
      B (v i) (v j) ∈ A ∧ B (v i) (E (v j)) ∈ A := by
  have pd : Disjoint (⊤ : Submodule F V) (Submodule.orthogonalBilin B ⊤) :=
    Submodule.disjoint_def.mpr fun x _ h => bd x fun y => h y Submodule.mem_top
  obtain ⟨s,hs,hs'⟩ := span br be bh bl hel he hl hn hn' ha ha' han har
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) pd
  have h := Submodule.exists_fun_fin_finrank_span_eq F s
  rw [hs, finrank_top] at h
  obtain ⟨v,hv,hv',hvi⟩ := h
  refine ⟨Basis.mk hvi hv'.ge,fun i j => ?_⟩
  simpa only [Basis.coe_mk] using hs' _ (hv i) _ (hv j)

end StringFrame

/-- Use the last nonzero image of the lowering operator, remove a
nondegenerate block, then take a basis inside the resulting spanning set. -/
theorem stringFrame : StringFrameStatement := by
  intro F _ _ V _ _ _ B E H L A br bd be bh bl hn hn' hel he hl ha ha' han har
  exact StringFrame.sesqui (B := B) br bd.2 be bh bl hel he hl hn hn' ha ha' han
    (fun _ _ => har _)

end Langlands.Endoscopy.Tempered
