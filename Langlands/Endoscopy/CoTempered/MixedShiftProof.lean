import Langlands.Endoscopy.CoTempered.MixedShift

/-! # Proof of the component comparison of AGIKMS Lemma 7.6.2 -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.Endoscopy.LocalFactor JacquetBlocks MixedReplacement

universe u g r i o w v j

namespace MixedShiftProof

section Generic
variable {W : Type w}

theorem correction_sq (φ : Multiset (W × ℕ)) (b : W) (d : ℕ) : correction φ b d ^ 2 = 1 := by
  unfold correction
  split_ifs
  · norm_num
  · rw [neg_sq, ← pow_mul, mul_comm, pow_mul]
    norm_num

theorem correction_ne (φ : Multiset (W × ℕ)) (b : W) (d : ℕ) : correction φ b d ≠ 0 := by
  intro h
  have := correction_sq φ b d
  rw [h] at this
  norm_num at this

theorem correction_sub_two (φ : Multiset (W × ℕ)) (b : W) {l : ℕ} (hl : 2 ≤ l) :
    correction φ b (l - 2) = correction φ b l := by
  have h : Even (l - 2) ↔ Even l := by
    rw [Nat.even_sub hl]
    simp
  unfold correction
  simp only [h]

theorem inv_of_sq {x : ℂ} (h : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h)

theorem mod_of_even_iff {a b : ℕ} (h : Even a ↔ Even b) : a % 2 = b % 2 := by
  rw [Nat.even_iff, Nat.even_iff] at h
  omega

theorem upperNeighbor_eq {φ : Multiset (W × ℕ)} {b : W} {n e : ℕ} (he : (b, e) ∈ φ)
    (hle : n ≤ e) (hmin : ∀ e', (b, e') ∈ φ → n ≤ e' → e ≤ e') : upperNeighbor φ b n = e := by
  obtain ⟨h1, h2, h3⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr ⟨e, he, hle⟩)
  exact le_antisymm (h3 e he hle) (hmin _ h1 h2)

theorem lowerNeighbor_eq {φ : Multiset (W × ℕ)} {b : W} {n e : ℕ} (he : (b, e) ∈ φ)
    (hlt : e < n) (hmax : ∀ e', (b, e') ∈ φ → e' < n → e' ≤ e) : lowerNeighbor φ b n = e := by
  obtain ⟨h1, h2, h3⟩ := lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr ⟨e, he, hlt⟩)
  exact le_antisymm (hmax _ h1 h2) (h3 e he hlt)

/-- Lemma 7.1.2 for `ψ` and `ψ₀` turns an equality of values into one of generator values. -/
theorem gen_of_p {S : DerivativeSystem.{w,v} W} (T : Setting.{w,v,j} S) (π : T.Summand) {d : ℕ}
    (hd : (T.b, d) ∈ T.φ₀) (h : T.p π T.b T.n = T.p₀ T.b d) :
    S.gen (T.dual π) T.b T.n = S.gen T.σ₀ T.b d := by
  rw [T.pairing π T.b T.n T.gl_mem, T.pairing₀ T.b d hd,
    correction_add_pair T.φ₀ T.b (T.parity d hd)] at h
  exact mul_left_cancel₀ (correction_ne _ _ _) h

/-- Case (1) of Lemma 7.1.3 for generator values, at a given upper neighbor `e`. -/
theorem gen_upper [DecidableEq W] {S : DerivativeSystem.{w,v} W} (hS : S.Criterion) (T : Setting.{w,v,j} S)
    (hI : T.Inputs) (π : T.Summand) (hπ : T.IsHNT π) {e : ℕ} (he : (T.b, e) ∈ T.φ₀)
    (hle : T.n ≤ e) (hmin : ∀ e', (T.b, e') ∈ T.φ₀ → T.n ≤ e' → e ≤ e') :
    S.gen (T.dual π) T.b T.n = S.gen T.σ₀ T.b e := by
  have h := Setting.upper_sign hS T hI π hπ ⟨e, he, hle⟩
  have hU : T.dUp = e := upperNeighbor_eq he hle hmin
  rw [hU] at h
  exact gen_of_p T π he h

/-- Case (2) of Lemma 7.1.3 for generator values, at a given lower neighbor `e > 0`. -/
theorem gen_lower [DecidableEq W] {S : DerivativeSystem.{w,v} W} (hS : S.Criterion) (T : Setting.{w,v,j} S)
    (hI : T.Inputs) (π : T.Summand) (hπ : T.IsHNT π) (hU : ∀ e', (T.b, e') ∈ T.φ₀ → e' < T.n)
    {e : ℕ} (he : (T.b, e) ∈ T.φ₀) (hlt : e < T.n)
    (hmax : ∀ e', (T.b, e') ∈ T.φ₀ → e' < T.n → e' ≤ e) :
    S.gen (T.dual π) T.b T.n = S.gen T.σ₀ T.b e := by
  have hU' : ¬∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d := fun ⟨d, hd, hle⟩ => by
    have := hU d hd
    omega
  have h := Setting.lower_sign hS T hI π hπ hU' (Or.inl ⟨e, he, hlt⟩)
  have hL : T.dLow = e := lowerNeighbor_eq he hlt hmax
  have hpos : e ≠ 0 := (T.len_pos _ he).ne'
  rw [hL, formalValue] at h
  simp only [hpos, ↓reduceIte] at h
  exact gen_of_p T π he h

/-- Case (2) of Lemma 7.1.3 at the formal length zero. -/
theorem gen_formal {S : DerivativeSystem.{w,v} W} (hS : S.Criterion) (T : Setting.{w,v,j} S)
    (hI : T.Inputs) (π : T.Summand) (hπ : T.IsHNT π) (hnone : ∀ e', (T.b, e') ∉ T.φ₀)
    (hev : Even T.n) : S.gen (T.dual π) T.b T.n = 1 := by
  have hU' : ¬∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d := fun ⟨d, hd, _⟩ => hnone d hd
  have h := Setting.lower_sign hS T hI π hπ hU' (Or.inr hev)
  have hd0 : T.dLow = 0 := by
    have : ¬(lowerLengths T.φ₀ T.b T.n).Nonempty := fun h => by
      obtain ⟨d, hd, _⟩ := lowerLengths_nonempty_iff.mp h
      exact hnone d hd
    simp [Setting.dLow, lowerNeighbor, this]
  rw [hd0, formalValue, T.pairing π T.b T.n T.gl_mem] at h
  simpa [correction, hev] using h

/-- A chain of highest derivatives carries the generator value of the lowered block, and leaves
the blocks below the final length and over other classes unchanged. -/
theorem chain_gen {S : DerivativeSystem.{w,v} W} (hS : S.Criterion) (b : W) :
    ∀ (l d : ℕ) (σ σ' : S.Rep), 2 * l < d → (b, d) ∈ S.param σ → S.chain b d l σ = some σ' →
      (b, d - 2 * l) ∈ S.param σ' ∧ S.gen σ' b (d - 2 * l) = S.gen σ b d ∧
      ∀ c e, (c, e) ∈ S.param σ → (c ≠ b ∨ e < d - 2 * l) →
        (c, e) ∈ S.param σ' ∧ S.gen σ' c e = S.gen σ c e := by
  intro l
  induction l with
  | zero =>
    intro d σ σ' _ hm h
    rw [DerivativeSystem.chain_zero] at h
    cases h
    rw [mul_zero, Nat.sub_zero]
    exact ⟨hm, rfl, fun c e h _ => ⟨h, rfl⟩⟩
  | succ l ih =>
    intro d σ σ' hd hm h
    rw [DerivativeSystem.chain_succ] at h
    rcases h1 : S.deriv b d σ with _ | σ₁
    · rw [h1] at h
      cases h
    · rw [h1, Option.bind_some] at h
      have hp := hS.param_deriv σ σ₁ b d (by omega) hm h1
      have hv := hS.gen_deriv_lowered σ σ₁ b d (by omega) hm h1
      have hm₁ : (b, d - 2) ∈ S.param σ₁ := by
        rw [hp, mem_lowerBlocks]
        exact Or.inr ⟨by omega, hm, rfl⟩
      obtain ⟨i1, i2, i3⟩ := ih (d - 2) σ₁ σ' (by omega) hm₁ h
      have he : d - 2 - 2 * l = d - 2 * (l + 1) := by omega
      rw [he] at i1 i2
      refine ⟨i1, i2.trans hv, fun c e hce hne => ?_⟩
      have hne' : (c, e) ≠ (b, d) := by
        intro heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases hne with h' | h'
        · exact h' rfl
        · omega
      have hce₁ : (c, e) ∈ S.param σ₁ := by
        rw [hp, mem_lowerBlocks]
        exact Or.inl ⟨hce, hne'⟩
      have hg := hS.gen_deriv_other σ σ₁ b d (by omega) hm h1 c e hce hne'
      obtain ⟨j1, j2⟩ := i3 c e hce₁ (by rw [he]; exact hne)
      exact ⟨j1, j2.trans hg⟩

theorem sign_neg [DecidableEq W] {b ρ : W} {n d t : ℕ}
    (h : b = ρ ∧ d ≤ n ∧ n < t ∧ n % 2 = d % 2) : jacquetSign b ρ n d t = -1 := by
  unfold jacquetSign
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem sign_pos [DecidableEq W] {b ρ : W} {n d t : ℕ}
    (h : ¬(b = ρ ∧ d ≤ n ∧ n < t ∧ n % 2 = d % 2)) : jacquetSign b ρ n d t = 1 := by
  unfold jacquetSign
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem mul_ext {f g : ℂ → ℂ} {v w : ℂ} (hf : ExtendsAtZero f v)
    (hg : ExtendsAtZero g w) : ExtendsAtZero (fun s => f s * g s) (v * w) := by
  obtain ⟨F, hF, eF, pF⟩ := hf
  obtain ⟨G, hG, eG, pG⟩ := hg
  exact ⟨_, hF.mul hG, by rw [Pi.mul_apply, eF, eG], pF.mul pG⟩

end Generic

/-! ## The chain and the smaller parameter -/

section Facts
variable {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
  {C : StarChain X.φ₀ X.p₀}

theorem m_two (hC : C.CaseC) : 2 ≤ C.m := by
  obtain ⟨-, -, h1, k, hk⟩ := hC
  omega

theorem bottom_mem : (C.ρ, C.d) ∈ X.φ₀ := C.mem C.d le_rfl C.dt rfl

theorem lower_mem (hC : C.CaseC) (h : 2 < C.d) : (C.ρ, C.d - 2) ∈ X.φ₀ := by
  obtain ⟨hl, -⟩ := hC
  rcases hl with h2 | hm
  · omega
  · exact hm

variable (M : MixedShift.Data.{u,g,r,i,o,w,v,j} X C)

/-- The removed and added blocks of the replacement, the blocks kept below `t`, and the
diagonal correction, from `MixedReplacementStatement`. -/
theorem base_facts (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) :
    M.S.param M.σ' + (Multiset.replicate (C.m - 2 + 1) (C.ρ, C.d) + {(C.ρ, C.t)}) =
        X.φ₀ + (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ, C.d - 2) else 0) ∧
      (∀ j, C.d ≤ j → j < C.t → (C.ρ, j) ∈ X.φ₀ → (C.ρ, j) ∈ M.S.param M.σ') ∧
      ((X.block = C.ρ → X.D.b % 2 = C.d % 2) →
        M.rankSign = correction X.φ₀ X.block X.D.b) := by
  have hm := m_two hC
  obtain ⟨-, h2, h3, -, -, -, -, -, -, h10⟩ :=
    hMR (MixedShift.replacement X C M.dual M.hρ M.hg) (fun _ => 1) (fun _ _ => True)
      (fun z hz => ⟨M.pos z hz, M.selfDual z hz, trivial⟩) C.hd C.dt C.parity.symm
      (show X.φ₀.count (C.ρ, C.d) = C.m - 2 + 2 by
        have : X.φ₀.count (C.ρ, C.d) = C.m := rfl
        omega)
      (C.mem C.t C.dt le_rfl C.parity) one_pos
  refine ⟨?_, fun j hj hjt hmem => ?_, h10⟩
  · rw [M.param']
    exact h2
  · rw [M.param']
    exact h3 j hj hjt hmem

include M in
theorem parity_b (e : ℕ) (he : (X.block, e) ∈ X.φ₀) : Even e ↔ Even X.D.b := by
  have h := M.mark.T.parity e (by rw [M.mark.label, M.mark.blocks]; exact he)
  rwa [M.mark.length] at h

include M in
theorem parity_ρ (hb : X.block = C.ρ) : X.D.b % 2 = C.d % 2 :=
  (mod_of_even_iff (parity_b M C.d (by rw [hb]; exact bottom_mem))).symm

theorem sub (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) {c : W} {e : ℕ}
    (h : (c, e) ∈ M.S.param M.σ') : (c, e) ∈ X.φ₀ := by
  have h' : (c, e) ∈ M.S.param M.σ' +
      (Multiset.replicate (C.m - 2 + 1) (C.ρ, C.d) + {(C.ρ, C.t)}) :=
    Multiset.mem_add.mpr (Or.inl h)
  rw [(base_facts M hMR hC).1, Multiset.mem_add] at h'
  rcases h' with h' | h'
  · exact h'
  · split_ifs at h' with h3
    · obtain ⟨-, he⟩ := Multiset.mem_replicate.mp h'
      rw [he]
      exact lower_mem hC h3
    · simp at h'

theorem sup (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) {c : W} {e : ℕ}
    (h : (c, e) ∈ X.φ₀) :
    (c, e) ∈ M.S.param M.σ' ∨ (c = C.ρ ∧ (e = C.d ∨ e = C.t)) := by
  have h' : (c, e) ∈ X.φ₀ +
      (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ, C.d - 2) else 0) :=
    Multiset.mem_add.mpr (Or.inl h)
  rw [← (base_facts M hMR hC).1] at h'
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton,
    Prod.mk.injEq] at h'
  rcases h' with h' | h' | h'
  · exact Or.inl h'
  · right
    tauto
  · right
    tauto

theorem sup_ne (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) {c : W} {e : ℕ}
    (hc : c ≠ C.ρ) (h : (c, e) ∈ X.φ₀) : (c, e) ∈ M.S.param M.σ' :=
  (sup M hMR hC h).resolve_right fun h' => hc h'.1

theorem keep (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) {e : ℕ} (h1 : C.d ≤ e)
    (h2 : e < C.t) (h3 : e % 2 = C.d % 2) : (C.ρ, e) ∈ M.S.param M.σ' :=
  (base_facts M hMR hC).2.1 e h1 h2 (C.mem e h1 h2.le h3)

theorem lower_mem' (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) (h : 2 < C.d) :
    (C.ρ, C.d - 2) ∈ M.S.param M.σ' := by
  have hdt := C.dt
  rcases sup M hMR hC (lower_mem hC h) with h' | ⟨-, h' | h'⟩
  · exact h'
  · omega
  · omega

theorem top_not (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) :
    (C.ρ, C.t) ∉ M.S.param M.σ' := by
  have hm := m_two hC
  have hd := C.hd
  have hdt := C.dt
  have hmd : X.φ₀.count (C.ρ, C.d) = C.m := rfl
  have hc := congrArg (Multiset.count (C.ρ, C.t)) (base_facts M hMR hC).1
  have hL : Multiset.count (C.ρ, C.t)
      (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ, C.d - 2) else 0) = 0 := by
    split_ifs
    · rw [Multiset.count_eq_zero, Multiset.mem_replicate]
      rintro ⟨-, h⟩
      have := congrArg Prod.snd h
      simp only at this
      omega
    · exact Multiset.count_zero _
  simp only [Multiset.count_add] at hc
  rw [hL, Multiset.count_singleton_self, Multiset.count_replicate] at hc
  rw [← Multiset.count_eq_zero]
  rcases C.dt.lt_or_eq with hlt | heq
  · have h1 := C.single C.t hlt le_rfl C.parity
    have hne : (C.ρ, C.d) ≠ (C.ρ, C.t) := fun h => by
      have := congrArg Prod.snd h
      simp only at this
      omega
    simp only [hne, ↓reduceIte] at hc
    omega
  · have h1 : X.φ₀.count (C.ρ, C.t) = C.m := by rw [← heq]; rfl
    simp only [heq, ↓reduceIte] at hc
    omega

theorem above_not (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) {e : ℕ}
    (h1 : C.t ≤ e) (h2 : e % 2 = C.d % 2) : (C.ρ, e) ∉ M.S.param M.σ' := by
  rcases h1.lt_or_eq with hlt | rfl
  · exact fun h => C.absent e hlt h2 (sub M hMR hC h)
  · exact top_not M hMR hC

/-! ## Generator values of `σ₀` and `σ₀'` -/

theorem gen_eq {c : W} {e : ℕ} (h : (c, e) ∈ M.S.param M.σ')
    (hn : ¬(c = C.ρ ∧ C.d ≤ e ∧ e + 2 ≤ C.t ∧ e % 2 = C.d % 2)) :
    M.S.gen M.σ' c e = M.S.gen M.σ c e := by
  rw [M.gen' c e h]
  unfold shifted
  split_ifs with hc
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    exact absurd ⟨h1, by omega, h3, by omega⟩ hn
  · rfl

theorem gen_shift {e : ℕ} (h : (C.ρ, e) ∈ M.S.param M.σ') (h1 : C.d ≤ e) (h2 : e + 2 ≤ C.t)
    (h3 : e % 2 = C.d % 2) : M.S.gen M.σ' C.ρ e = M.S.gen M.σ C.ρ (e + 2) := by
  rw [M.gen' _ _ h]
  unfold shifted
  split_ifs with hc
  · rfl
  · exact absurd ⟨rfl, by omega, h2, by omega⟩ hc

theorem gen_neg {l : ℕ} (h1 : C.d < l) (h2 : l ≤ C.t) (h3 : l % 2 = C.d % 2) :
    M.S.gen M.σ C.ρ l = -M.S.gen M.σ C.ρ (l - 2) := by
  have h := C.signs l h1 h2 h3
  rw [M.values _ _ (C.mem l h1.le h2 h3),
    M.values _ _ (C.mem (l - 2) (by omega) (by omega) (by omega)),
    correction_sub_two _ _ (by omega : 2 ≤ l), ← mul_neg] at h
  exact mul_left_cancel₀ (correction_ne _ _ _) h

theorem gen_two (hC : C.CaseC) (hd : C.d = 2) : M.S.gen M.σ C.ρ 2 = -1 := by
  have hm : (C.ρ, 2) ∈ X.φ₀ := by rw [← hd]; exact bottom_mem
  obtain ⟨-, h, -⟩ := hC
  rw [hd, M.values _ _ hm] at h
  simpa [formalValue, correction] using h

theorem gen_bottom (hC : C.CaseC) (hd : 2 < C.d) :
    M.S.gen M.σ C.ρ C.d = -M.S.gen M.σ C.ρ (C.d - 2) := by
  have hm := lower_mem hC hd
  obtain ⟨-, h, -⟩ := hC
  simp only [formalValue, show C.d - 2 ≠ 0 by omega, ↓reduceIte] at h
  rw [M.values _ _ bottom_mem, M.values _ _ hm, correction_sub_two _ _ C.hd, ← mul_neg] at h
  exact mul_left_cancel₀ (correction_ne _ _ _) h

/-! ## The Aubert dual `π̂` of the original member -/

theorem hat_restrict (h : (X.block, X.D.b) ∈ X.φ₀) :
    M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b = M.S.gen M.σ X.block X.D.b := by
  have h' := M.mark.T.restrict M.mark.summand X.block X.D.b (by rw [M.mark.blocks]; exact h)
  rwa [M.mark.atBase] at h'

theorem hat_upper {e : ℕ} (he : (X.block, e) ∈ X.φ₀) (hle : X.D.b ≤ e)
    (hmin : ∀ e', (X.block, e') ∈ X.φ₀ → X.D.b ≤ e' → e ≤ e') :
    M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b = M.S.gen M.σ X.block e := by
  have h := gen_upper M.criterion M.mark.T M.mark.inputs M.mark.summand M.mark.hnt (e := e)
    (by rw [M.mark.label, M.mark.blocks]; exact he) (by rw [M.mark.length]; exact hle)
    (by rw [M.mark.label, M.mark.blocks, M.mark.length]; exact hmin)
  rwa [M.mark.label, M.mark.length, M.mark.atBase] at h

theorem hat_lower {e : ℕ} (hU : ∀ e', (X.block, e') ∈ X.φ₀ → e' < X.D.b)
    (he : (X.block, e) ∈ X.φ₀) (hlt : e < X.D.b)
    (hmax : ∀ e', (X.block, e') ∈ X.φ₀ → e' < X.D.b → e' ≤ e) :
    M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b = M.S.gen M.σ X.block e := by
  have h := gen_lower M.criterion M.mark.T M.mark.inputs M.mark.summand M.mark.hnt
    (by rw [M.mark.label, M.mark.blocks, M.mark.length]; exact hU) (e := e)
    (by rw [M.mark.label, M.mark.blocks]; exact he) (by rw [M.mark.length]; exact hlt)
    (by rw [M.mark.label, M.mark.blocks, M.mark.length]; exact hmax)
  rwa [M.mark.label, M.mark.length, M.mark.atBase] at h

theorem hat_formal (hnone : ∀ e', (X.block, e') ∉ X.φ₀) (hev : Even X.D.b) :
    M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b = 1 := by
  have h := gen_formal M.criterion M.mark.T M.mark.inputs M.mark.summand M.mark.hnt
    (by rw [M.mark.label, M.mark.blocks]; exact hnone) (by rw [M.mark.length]; exact hev)
  rwa [M.mark.label, M.mark.length] at h

/-! ## The tempered label `τ` of `π̂'` -/

/-- The representation `τ` as the summand of `ρ_GL ⋊ σ₀'` in the setting of Lemma 7.1.3,
with the values given by Lemma 7.1.2. -/
def tauSetting (hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b))
    (hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2) : Setting.{w,v,0} M.S where
  φ₀ := M.S.param M.σ'
  b := X.block
  n := X.D.b
  n_pos := X.D.factors.b.pos
  len_pos := hlen
  parity := hpar
  σ₀ := M.σ'
  param₀ := rfl
  p₀ := fun c e => correction (M.S.param M.σ') c e * M.S.gen M.σ' c e
  pairing₀ := fun _ _ _ => rfl
  Summand := Unit
  dual := fun _ => M.τ
  param := fun _ => M.paramτ
  p := fun _ c e => correction (M.S.param M.σ' + Multiset.replicate 2 (X.block, X.D.b)) c e *
    M.S.gen M.τ c e
  pairing := fun _ _ _ _ => rfl
  restrict := fun _ => M.restrict
  separate := fun _ _ _ => Subsingleton.elim _ _
  IsHNT := fun _ => True

theorem tau_inputs (hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b))
    (hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2)
    (hE : ¬(X.block = C.ρ ∧ C.t = C.d ∧ C.d ≤ X.D.b) ∨
      ∃ e, (X.block, e) ∈ M.S.param M.σ' ∧ X.D.b ≤ e)
    (hB : Even X.D.b ∨ ∃ e, (X.block, e) ∈ M.S.param M.σ') :
    (tauSetting M hpar hlen).Inputs :=
  { upper := fun _ _ _ hlt hc => M.upper hlt hc
    lower := fun _ _ hU => M.lower (hE.resolve_right hU) fun e he => by
      by_contra h
      exact hU ⟨e, he, (by omega : X.D.b ≤ e)⟩
    branch := fun h1 h2 => (hB.elim h1 fun ⟨e, he⟩ => h2 e he).elim }

theorem tau_upper (hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b))
    (hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2) {e : ℕ} (he : (X.block, e) ∈ M.S.param M.σ')
    (hle : X.D.b ≤ e) (hmin : ∀ e', (X.block, e') ∈ M.S.param M.σ' → X.D.b ≤ e' → e ≤ e') :
    M.S.gen M.τ X.block X.D.b = M.S.gen M.σ' X.block e :=
  gen_upper M.criterion (tauSetting M hpar hlen)
    (tau_inputs M hpar hlen (Or.inr ⟨e, he, hle⟩) (Or.inr ⟨e, he⟩)) () trivial he hle hmin

theorem tau_lower (hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b))
    (hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2) (hE : ¬(X.block = C.ρ ∧ C.t = C.d ∧ C.d ≤ X.D.b))
    (hU : ∀ e', (X.block, e') ∈ M.S.param M.σ' → e' < X.D.b) {e : ℕ}
    (he : (X.block, e) ∈ M.S.param M.σ') (hlt : e < X.D.b)
    (hmax : ∀ e', (X.block, e') ∈ M.S.param M.σ' → e' < X.D.b → e' ≤ e) :
    M.S.gen M.τ X.block X.D.b = M.S.gen M.σ' X.block e :=
  gen_lower M.criterion (tauSetting M hpar hlen)
    (tau_inputs M hpar hlen (Or.inl hE) (Or.inr ⟨e, he⟩)) () trivial hU he hlt hmax

theorem tau_formal (hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b))
    (hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2) (hE : ¬(X.block = C.ρ ∧ C.t = C.d ∧ C.d ≤ X.D.b))
    (hnone : ∀ e', (X.block, e') ∉ M.S.param M.σ') (hev : Even X.D.b) :
    M.S.gen M.τ X.block X.D.b = 1 :=
  gen_formal M.criterion (tauSetting M hpar hlen)
    (tau_inputs M hpar hlen (Or.inl hE) (Or.inl hev)) () trivial hnone hev

/-! ## The comparison of the two values -/

/-- The core of Lemma 7.6.2: `⟨ŝ_u, π̂'⟩ = jacquetSign · ⟨ŝ_u, π̂⟩` on the generator values. -/
theorem value_eq (hMR : MixedReplacementStatement.{w}) (hC : C.CaseC) :
    M.value = jacquetSign X.block C.ρ X.D.b C.d C.t *
      M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b := by
  have hS := M.criterion
  have hd := C.hd
  have hdt := C.dt
  have hpt := C.parity
  have hn : 0 < X.D.b := X.D.factors.b.pos
  have hpar : ∀ e, (X.block, e) ∈ M.S.param M.σ' → (Even e ↔ Even X.D.b) :=
    fun e he => parity_b M e (sub M hMR hC he)
  have hlen : ∀ x ∈ M.S.param M.σ', 0 < x.2 := fun x hx => M.pos x (sub M hMR hC hx)
  have hρpar : ∀ e, (C.ρ, e) ∈ X.φ₀ → X.block = C.ρ → e % 2 = C.d % 2 := fun e he hb => by
    have h1 := mod_of_even_iff (parity_b M e (by rw [hb]; exact he))
    have h2 := parity_ρ M hb
    omega
  unfold MixedShift.Data.value
  by_cases hE : X.block = C.ρ ∧ C.t = C.d ∧ C.d ≤ X.D.b
  · -- The endpoint case `b = ρ`, `t = d ≤ n`.
    obtain ⟨hb, htd, hdn⟩ := hE
    have hnd := parity_ρ M hb
    rw [sign_pos (fun ⟨_, _, h, _⟩ => by omega), one_mul]
    obtain ⟨τ', hch, hder⟩ := M.endpoint hb htd hdn
    have hτn : (C.ρ, X.D.b) ∈ M.S.param M.τ := by
      rw [M.paramτ, ← hb]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨two_ne_zero, rfl⟩))
    obtain ⟨i1, i2, i3⟩ :=
      chain_gen hS C.ρ ((X.D.b - C.d) / 2) X.D.b M.τ τ' (by omega) hτn hch
    have hl : X.D.b - 2 * ((X.D.b - C.d) / 2) = C.d := by omega
    rw [hl] at i1 i2 i3
    have hτval : M.S.gen M.τ C.ρ X.D.b = M.S.gen M.σ C.ρ C.d := by
      have hnone := (hS.deriv_eq_none_iff τ' C.ρ C.d hd i1).mp hder
      rcases Nat.lt_or_ge 2 C.d with h3 | h2
      · rcases hnone with ⟨-, -, hne⟩ | ⟨h2, -⟩
        · have h1 := lower_mem' M hMR hC h3
          have hτ : (C.ρ, C.d - 2) ∈ M.S.param M.τ := by
            rw [M.paramτ]
            exact Multiset.mem_add.mpr (Or.inl h1)
          obtain ⟨-, j2⟩ := i3 C.ρ (C.d - 2) hτ (Or.inr (by omega))
          rw [j2, M.restrict _ _ h1, gen_eq M h1 (fun ⟨_, h, _⟩ => by omega), i2] at hne
          have hx := hS.gen_sq M.τ C.ρ X.D.b hτn
          have hy := hS.gen_sq M.σ C.ρ (C.d - 2) (by rw [M.param]; exact lower_mem hC h3)
          rw [gen_bottom M hC h3]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
          · exact absurd h hne
          · exact h
        · omega
      · have hd2 : C.d = 2 := by omega
        rcases hnone with ⟨h3, -⟩ | ⟨-, hv⟩
        · omega
        · rw [← i2, hd2, hv, gen_two M hC hd2]
    have hhat : M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b =
        M.S.gen M.σ C.ρ C.d := by
      rcases hdn.lt_or_eq with hlt | heq
      · have hbel : ∀ e', (X.block, e') ∈ X.φ₀ → e' ≤ C.d := fun e' he' => by
          have h1 := hρpar e' (by rw [← hb]; exact he') hb
          by_contra h
          exact C.absent e' (by omega) h1 (by rw [← hb]; exact he')
        rw [hat_lower M (e := C.d) (fun e' he' => by have := hbel e' he'; omega)
          (by rw [hb]; exact bottom_mem) hlt (fun e' he' _ => hbel e' he'), hb]
      · rw [hat_restrict M (by rw [hb, ← heq]; exact bottom_mem), hb, ← heq]
    rw [hhat, ← hτval, hb]
  by_cases hmem : (X.block, X.D.b) ∈ M.S.param M.σ'
  · -- The GL block is a block of `σ₀'`.
    rw [M.restrict _ _ hmem]
    by_cases hs : X.block = C.ρ ∧ C.d ≤ X.D.b ∧ X.D.b < C.t ∧ X.D.b % 2 = C.d % 2
    · rw [sign_neg hs]
      obtain ⟨hb, h1, h2, h3⟩ := hs
      have hmemρ : (C.ρ, X.D.b) ∈ M.S.param M.σ' := by rw [← hb]; exact hmem
      rw [hat_restrict M (by rw [hb]; exact C.mem _ h1 h2.le h3), hb,
        gen_shift M hmemρ h1 (by omega) h3,
        gen_neg M (l := X.D.b + 2) (by omega) (by omega) (by omega),
        Nat.add_sub_cancel, neg_one_mul]
    · rw [sign_pos hs, one_mul,
        gen_eq M hmem (fun ⟨h1, h2, h3, h4⟩ => hs ⟨h1, h2, by omega, h4⟩),
        hat_restrict M (sub M hMR hC hmem)]
  -- The GL block is not a block of `σ₀'`.
  have hs : ¬(X.block = C.ρ ∧ C.d ≤ X.D.b ∧ X.D.b < C.t ∧ X.D.b % 2 = C.d % 2) :=
    fun ⟨hb, h1, h2, h3⟩ => hmem (by rw [hb]; exact keep M hMR hC h1 h2 h3)
  rw [sign_pos hs, one_mul]
  by_cases hU : ∃ e, (X.block, e) ∈ M.S.param M.σ' ∧ X.D.b ≤ e
  · -- An upper neighbor in `σ₀'`.
    obtain ⟨hm1, hle1, hmin1⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hU)
    rw [tau_upper M hpar hlen hm1 hle1 hmin1]
    by_cases hb : X.block = C.ρ
    · have hnd := parity_ρ M hb
      have hm1' : (C.ρ, upperNeighbor (M.S.param M.σ') X.block X.D.b) ∈ M.S.param M.σ' := by
        rw [← hb]; exact hm1
      have hep : upperNeighbor (M.S.param M.σ') X.block X.D.b % 2 = C.d % 2 := by
        have := mod_of_even_iff (hpar _ hm1)
        omega
      have hne : X.D.b < C.d := by
        by_contra hge
        rcases Nat.lt_or_ge (upperNeighbor (M.S.param M.σ') X.block X.D.b) C.t with het | het
        · exact hmem (by rw [hb]; exact keep M hMR hC (by omega) (by omega) hnd)
        · exact above_not M hMR hC het hep hm1'
      have hd3 : 2 < C.d := by omega
      have hed : upperNeighbor (M.S.param M.σ') X.block X.D.b ≤ C.d - 2 :=
        hmin1 _ (by rw [hb]; exact lower_mem' M hMR hC hd3) (by omega)
      rw [gen_eq M hm1 (fun ⟨_, h, _⟩ => by omega)]
      refine (hat_upper M (sub M hMR hC hm1) hle1 fun e' he' hle' => ?_).symm
      by_cases he'd : e' < C.d
      · rcases sup M hMR hC he' with h | ⟨-, h | h⟩
        · exact hmin1 e' h hle'
        · omega
        · omega
      · omega
    · rw [gen_eq M hm1 (fun ⟨h, _⟩ => hb h)]
      exact (hat_upper M (sub M hMR hC hm1) hle1
        fun e' he' hle' => hmin1 e' (sup_ne M hMR hC hb he') hle').symm
  · -- No upper neighbor in `σ₀'`.
    have hU' : ∀ e, (X.block, e) ∈ M.S.param M.σ' → e < X.D.b := fun e he => by
      by_contra h
      exact hU ⟨e, he, by omega⟩
    by_cases hch : ¬Even X.D.b ∧ ∀ e, (X.block, e) ∉ M.S.param M.σ'
    · exact M.choice hch.1 hch.2
    by_cases hb : X.block = C.ρ
    · have hnd := parity_ρ M hb
      have hdt' : C.d < C.t := by
        by_contra h
        have hnd' : X.D.b < C.d := by
          by_contra h'
          exact hE ⟨hb, by omega, by omega⟩
        have := hU' (C.d - 2) (by rw [hb]; exact lower_mem' M hMR hC (by omega))
        omega
      have hm2 : (X.block, C.t - 2) ∈ M.S.param M.σ' := by
        rw [hb]; exact keep M hMR hC (by omega) (by omega) (by omega)
      have htn : C.t ≤ X.D.b := by
        have := hU' _ hm2
        omega
      have hmax : ∀ e', (X.block, e') ∈ M.S.param M.σ' → e' < X.D.b → e' ≤ C.t - 2 := by
        intro e' he' _
        have h1 := mod_of_even_iff (hpar e' he')
        by_contra h
        exact above_not M hMR hC (e := e') (by omega) (by omega) (by rw [← hb]; exact he')
      have hτ : M.S.gen M.τ X.block X.D.b = M.S.gen M.σ C.ρ C.t := by
        rw [tau_lower M hpar hlen hE hU' hm2 (by omega) hmax, hb,
          gen_shift M (by rw [← hb]; exact hm2) (by omega) (by omega) (by omega),
          Nat.sub_add_cancel (by omega : 2 ≤ C.t)]
      have hhat : M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b =
          M.S.gen M.σ C.ρ C.t := by
        rcases htn.lt_or_eq with hlt | heq
        · have hbel : ∀ e', (X.block, e') ∈ X.φ₀ → e' ≤ C.t := fun e' he' => by
            have h1 := hρpar e' (by rw [← hb]; exact he') hb
            by_contra h
            exact C.absent e' (by omega) h1 (by rw [← hb]; exact he')
          rw [hat_lower M (e := C.t) (fun e' he' => by have := hbel e' he'; omega)
            (by rw [hb]; exact C.mem C.t C.dt le_rfl C.parity) hlt
            (fun e' he' _ => hbel e' he'), hb]
        · rw [hat_restrict M (by rw [hb, ← heq]; exact C.mem C.t C.dt le_rfl C.parity), hb,
            ← heq]
      rw [hτ, hhat]
    · by_cases hex : ∃ e, (X.block, e) ∈ M.S.param M.σ'
      · obtain ⟨e0, he0⟩ := hex
        obtain ⟨hm1, hlt1, hmax1⟩ :=
          lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr ⟨e0, he0, hU' e0 he0⟩)
        rw [tau_lower M hpar hlen hE hU' hm1 hlt1 hmax1, gen_eq M hm1 (fun ⟨h, _⟩ => hb h)]
        exact (hat_lower M (fun e' he' => hU' e' (sup_ne M hMR hC hb he')) (sub M hMR hC hm1)
          hlt1 fun e' he' hlt' => hmax1 e' (sup_ne M hMR hC hb he') hlt').symm
      · replace hex : ∀ e, (X.block, e) ∉ M.S.param M.σ' := fun e he => hex ⟨e, he⟩
        have hev : Even X.D.b := by
          by_contra h
          exact hch ⟨h, hex⟩
        rw [tau_formal M hpar hlen hE hex hev,
          hat_formal M (fun e he => hex e (sup_ne M hMR hC hb he)) hev]

end Facts

end MixedShiftProof

open MixedShiftProof

theorem mixedShift : MixedShiftStatement.{u,g,r,i,o,w,v,j} := by
  intro hMR hMG hIZ hRZ hJZ W _ X C D' hC H M hext hb hres hsq
  have hval := value_eq M hMR hC
  have hamb : X.D.ambientValue = correction X.φ₀ X.block X.D.b *
      M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b := by
    rw [M.mark.marked, M.mark.T.pairing _ _ _ M.mark.T.gl_mem, correction_add_pair _ _ Iff.rfl,
      M.mark.blocks, M.mark.label, M.mark.length]
  have hrank : M.rankSign = correction X.φ₀ X.block X.D.b :=
    (base_facts M hMR hC).2.2 (parity_ρ M)
  have hg2 : M.S.gen (M.mark.T.dual M.mark.summand) X.block X.D.b ^ 2 = 1 := by
    have h := M.criterion.gen_sq _ _ _ ((M.mark.T.mem_param M.mark.summand).mpr (Or.inr rfl))
    rwa [M.mark.label, M.mark.length] at h
  have hc2 := correction_sq X.φ₀ X.block X.D.b
  have hs2 : jacquetSign X.block C.ρ X.D.b C.d C.t ^ 2 = 1 := by
    unfold jacquetSign
    split_ifs <;> norm_num
  have hX2 : X.D.ambientValue ^ 2 = 1 := by rw [hamb, mul_pow, hc2, hg2, one_mul]
  have hcross : ExtendsAtZero (MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ
      H.A (swapRep X.D.factors.gl))
      (jacquetSign X.block C.ρ X.D.b C.d C.t * D'.ambientValue / X.D.ambientValue) := by
    obtain ⟨F, hF, hF0, hfF⟩ := hext
    refine ⟨fun z => correction X.φ₀ X.block X.D.b * F z, analyticAt_const.mul hF, ?_, ?_⟩
    · show _ * F 0 = _
      rw [hF0, hval, hamb, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv_of_sq hs2,
        inv_of_sq hg2, inv_of_sq hc2]
      ring
    · filter_upwards [hfF] with z hz
      rw [← hz, hrank, ← mul_assoc, ← sq, hc2, one_mul]
  refine ⟨hcross, fun hD' => ?_⟩
  have hG := hMG hIZ hRZ hJZ X C D' hC H
  obtain ⟨hJ1, hJ2⟩ := hJZ hIZ H.q H.Z X.block C.ρ X.D.b C.d C.t H.hq H.unitary H.inverse
    H.trivial X.D.factors.b.pos C.hd C.dt C.parity.symm
  have hjp : ExtendsAtZero (jacquetProduct H.q H.Z X.D.b C.d C.t)
      (jacquetSign X.block C.ρ X.D.b C.d C.t) := by
    obtain ⟨F, hF, hF0, hfF⟩ := hJ2
    exact ⟨F, hF, hF0, hJ1.trans hfF⟩
  unfold StarData.Equation at hD' ⊢
  rw [hb, hres] at hD'
  obtain ⟨F, hF, hF0, hfF⟩ := mul_ext (mul_ext hjp hD') hcross
  refine ⟨F, hF, ?_, hG.trans hfF⟩
  rw [hF0]
  by_cases hev : Even X.D.b
  · simp only [hev, ↓reduceIte, div_eq_mul_inv]
    rw [inv_of_sq hX2]
    linear_combination (X.D.ambientValue * D'.ambientValue ^ 2) * hs2 +
      X.D.ambientValue * hsq
  · simp only [hev, ↓reduceIte, div_eq_mul_inv]
    rw [inv_of_sq hX2]
    linear_combination
      (X.D.ambientValue * D'.ambientValue ^ 2 * X.D.residualValue⁻¹) * hs2 +
      (X.D.ambientValue * X.D.residualValue⁻¹) * hsq

end Langlands.Endoscopy.CoTempered
