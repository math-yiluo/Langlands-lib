import Langlands.Endoscopy.Packet.GeneratorSign

/-! # Neighboring block signs for a highly non-tempered summand

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma 7.1.3, pp. 120–122, in good
parity. Parameters are multisets of blocks `ρ ⊠ S_d`, recorded as pairs of a Weil class and a
length. Theorem C.4.3 enters through `DerivativeSystem.Criterion`, at the full multiplicity of the
block that is lowered. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v w

variable {W : Type u}

/-! ## Blocks -/

/-- The parameter `φ - (ρ ⊠ S_d)^{⊕k} ⊕ (ρ ⊠ S_{d-2})^{⊕k}` of Theorem C.4.3, where `ρ` is the
class `b` and `k` is the multiplicity of `(b, d)` in `φ`. For `d = 2` the blocks are deleted. -/
def lowerBlocks (b : W) (d : ℕ) (φ : Multiset (W × ℕ)) : Multiset (W × ℕ) :=
  φ.filter (· ≠ (b, d)) + if 2 < d then Multiset.replicate (φ.count (b, d)) (b, d - 2) else 0

theorem mem_lowerBlocks {b : W} {d : ℕ} {φ : Multiset (W × ℕ)} {x : W × ℕ} :
    x ∈ lowerBlocks b d φ ↔ (x ∈ φ ∧ x ≠ (b, d)) ∨ (2 < d ∧ (b, d) ∈ φ ∧ x = (b, d - 2)) := by
  unfold lowerBlocks
  split_ifs with h
  · simp only [Multiset.mem_add, Multiset.mem_filter, Multiset.mem_replicate,
      Multiset.count_ne_zero, h, true_and]
  · simp only [Multiset.mem_add, Multiset.mem_filter, Multiset.notMem_zero, or_false, h,
      false_and]

theorem snd_eq_of_pair_eq {b c : W} {x y : ℕ} (h : (b, x) = (c, y)) : x = y :=
  congrArg Prod.snd h

theorem pair_ne {b : W} {x y : ℕ} (h : x ≠ y) : (b, x) ≠ (b, y) :=
  fun e => h (snd_eq_of_pair_eq e)

/-! ## Tempered derivatives -/

/-- Irreducible tempered representations of good parity of the classical groups considered, with
their L-parameters as multisets of blocks, the values `⟨e(ρ, d, 1), σ⟩_φ` of their characters at
the generators, and their highest derivatives. For `2x + 1 = d`, `deriv b d σ` is
`D^{(k)}_{ρ|·|^x}(σ)`, where `ρ` is the class `b` and `k` is the multiplicity of `(b, d)` in the
parameter of `σ`, and `none` stands for zero. -/
structure DerivativeSystem (W : Type u) where
  /-- The representations. -/
  Rep : Type v
  /-- The L-parameter, as the multiset of its blocks `ρ ⊠ S_d`. -/
  param : Rep → Multiset (W × ℕ)
  /-- The value of the character at the generator `e(ρ, d, 1)`. -/
  gen : Rep → W → ℕ → ℂ
  /-- The derivative `D^{(k)}_{ρ|·|^x}` at the full multiplicity `k`. -/
  deriv : W → ℕ → Rep → Option Rep

namespace DerivativeSystem
variable (S : DerivativeSystem.{u, v} W)

/-- Theorem C.4.3 at the full multiplicity of a block of length `d ≥ 2`, that is `x > 0`, together
with the values `±1` of the characters at the generators. The parameter and the character of a
nonzero derivative are those of Proposition C.4.1: the generator of a lowered block maps to the
generator of length `d - 2`, the other generators are unchanged. -/
structure Criterion : Prop where
  gen_sq : ∀ σ c e, (c, e) ∈ S.param σ → S.gen σ c e ^ 2 = 1
  deriv_eq_none_iff : ∀ σ b d, 2 ≤ d → (b, d) ∈ S.param σ →
    (S.deriv b d σ = none ↔
      (3 ≤ d ∧ (b, d - 2) ∈ S.param σ ∧ S.gen σ b d ≠ S.gen σ b (d - 2)) ∨
        (d = 2 ∧ S.gen σ b 2 = -1))
  param_deriv : ∀ σ σ' b d, 2 ≤ d → (b, d) ∈ S.param σ → S.deriv b d σ = some σ' →
    S.param σ' = lowerBlocks b d (S.param σ)
  gen_deriv_lowered : ∀ σ σ' b d, 3 ≤ d → (b, d) ∈ S.param σ → S.deriv b d σ = some σ' →
    S.gen σ' b (d - 2) = S.gen σ b d
  gen_deriv_other : ∀ σ σ' b d, 2 ≤ d → (b, d) ∈ S.param σ → S.deriv b d σ = some σ' →
    ∀ c e, (c, e) ∈ S.param σ → (c, e) ≠ (b, d) → S.gen σ' c e = S.gen σ c e

/-- Successive highest derivatives over the class `b` at the lengths `d, d - 2, …, d - 2l + 2`,
that is at the exponents `x, x - 1, …, x - l + 1` for `2x + 1 = d`. -/
def chain (b : W) : ℕ → ℕ → S.Rep → Option S.Rep
  | _, 0, σ => some σ
  | d, l + 1, σ => (S.deriv b d σ).bind (chain b (d - 2) l)

theorem chain_zero (b : W) (d : ℕ) (σ : S.Rep) : S.chain b d 0 σ = some σ := rfl

theorem chain_succ (b : W) (d l : ℕ) (σ : S.Rep) :
    S.chain b d (l + 1) σ = (S.deriv b d σ).bind (S.chain b (d - 2) l) := rfl

theorem chain_add (b : W) (m : ℕ) : ∀ (j d : ℕ) (σ : S.Rep),
    S.chain b d (j + m) σ = (S.chain b d j σ).bind (S.chain b (d - 2 * j) m) := by
  intro j
  induction j with
  | zero => intro d σ; simp [chain_zero]
  | succ j ih =>
    intro d σ
    rw [show j + 1 + m = (j + m) + 1 by omega, chain_succ, chain_succ, Option.bind_assoc]
    congr 1
    funext σ₁
    rw [ih, show d - 2 - 2 * j = d - 2 * (j + 1) by omega]

end DerivativeSystem

/-- The test at the end of a chain of `l ≥ 1` steps from the length `d`: at the length two the value
must differ from `-1`, and above it the value must agree with the value of the block of length
`d - 2l`, if present. -/
def ChainTest (φ : Multiset (W × ℕ)) (η : W → ℕ → ℂ) (b : W) (d l : ℕ) : Prop :=
  (d = 2 * l → η b d ≠ -1) ∧ (2 * l < d → (b, d - 2 * l) ∈ φ → η b d = η b (d - 2 * l))

namespace DerivativeSystem
variable {S : DerivativeSystem.{u, v} W}

/-- A chain of `l ≥ 1` derivatives from a block of length `d` with no block over `b` at the
intermediate lengths is nonzero exactly when `ChainTest` holds. -/
theorem chain_ne_none_iff (hS : S.Criterion) (b : W) :
    ∀ (l d : ℕ) (σ : S.Rep), 1 ≤ l → 2 * l ≤ d → (b, d) ∈ S.param σ →
      (∀ j, 0 < j → j < l → (b, d - 2 * j) ∉ S.param σ) →
      (S.chain b d l σ ≠ none ↔ ChainTest (S.param σ) (S.gen σ) b d l) := by
  intro l
  induction l with
  | zero => intro d σ h; omega
  | succ l ih =>
    intro d σ _ hd hmem hgap
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hchain : S.chain b d (0 + 1) σ = S.deriv b d σ := by
        rw [chain_succ]
        cases S.deriv b d σ <;> rfl
      rw [hchain, Ne, hS.deriv_eq_none_iff σ b d (by omega) hmem]
      unfold ChainTest
      constructor
      · intro h
        refine ⟨fun h2 he => h (Or.inr ⟨by omega, ?_⟩), fun h3 hm => ?_⟩
        · rwa [show d = 2 by omega] at he
        · by_contra hne
          exact h (Or.inl ⟨by omega, by rwa [show d - 2 * (0 + 1) = d - 2 by omega] at hm,
            by rwa [show d - 2 * (0 + 1) = d - 2 by omega] at hne⟩)
      · rintro ⟨h1, h2⟩ (⟨h3, hm, hne⟩ | ⟨h2', he⟩)
        · exact hne (by
            have := h2 (by omega) (by rwa [show d - 2 * (0 + 1) = d - 2 by omega])
            rwa [show d - 2 * (0 + 1) = d - 2 by omega] at this)
        · exact h1 (by omega) (by rwa [h2'])
    · have h3 : 3 ≤ d := by omega
      have hpred : (b, d - 2) ∉ S.param σ := by
        have := hgap 1 one_pos (by omega)
        rwa [show d - 2 * 1 = d - 2 by omega] at this
      obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, S.deriv b d σ = some σ₁ := by
        rcases h : S.deriv b d σ with _ | σ₁
        · exfalso
          rw [hS.deriv_eq_none_iff σ b d (by omega) hmem] at h
          rcases h with ⟨_, hm, _⟩ | ⟨h2, _⟩
          · exact hpred hm
          · omega
        · exact ⟨σ₁, rfl⟩
      have hchain : S.chain b d (l + 1) σ = S.chain b (d - 2) l σ₁ := by
        rw [chain_succ, hσ₁]
        rfl
      have hp := hS.param_deriv σ σ₁ b d (by omega) hmem hσ₁
      have hmem₁ : (b, d - 2) ∈ S.param σ₁ := by
        rw [hp, mem_lowerBlocks]
        exact Or.inr ⟨by omega, hmem, rfl⟩
      have hgap₁ : ∀ j, 0 < j → j < l → (b, d - 2 - 2 * j) ∉ S.param σ₁ := by
        intro j hj hjl
        rw [hp, mem_lowerBlocks]
        rintro (⟨hm, _⟩ | ⟨_, _, he⟩)
        · apply hgap (j + 1) (by omega) (by omega)
          rwa [show d - 2 * (j + 1) = d - 2 - 2 * j by omega]
        · have := snd_eq_of_pair_eq he
          omega
      rw [hchain, ih (d - 2) σ₁ hl (by omega) hmem₁ hgap₁]
      have hval : S.gen σ₁ b (d - 2) = S.gen σ b d := hS.gen_deriv_lowered σ σ₁ b d h3 hmem hσ₁
      have hmemiff : (b, d - 2 * (l + 1)) ∈ S.param σ₁ ↔ (b, d - 2 * (l + 1)) ∈ S.param σ := by
        rw [hp, mem_lowerBlocks]
        constructor
        · rintro (⟨hm, _⟩ | ⟨_, _, he⟩)
          · exact hm
          · have := snd_eq_of_pair_eq he
            omega
        · intro hm
          exact Or.inl ⟨hm, pair_ne (by omega)⟩
      have hother : ∀ hm : (b, d - 2 * (l + 1)) ∈ S.param σ,
          S.gen σ₁ b (d - 2 * (l + 1)) = S.gen σ b (d - 2 * (l + 1)) := fun hm =>
        hS.gen_deriv_other σ σ₁ b d (by omega) hmem hσ₁ _ _ hm (pair_ne (by omega))
      unfold ChainTest
      rw [hval, show d - 2 - 2 * l = d - 2 * (l + 1) by omega]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => h1 (by omega), fun hlt hm => ?_⟩
        rw [h2 (by omega) (hmemiff.mpr hm), hother hm]
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => h1 (by omega), fun hlt hm => ?_⟩
        rw [h2 (by omega) (hmemiff.mp hm), hother (hmemiff.mp hm)]

end DerivativeSystem

/-! ## The correction of Lemma 7.1.2 -/

/-- The number of blocks over the class `b`, of any length and counted with multiplicity. -/
def baseCount (φ : Multiset (W × ℕ)) (b : W) : ℕ := (φ.map Prod.fst).count b

/-- The ratio `⟨e(ρ, 1, d), π⟩_ψ / ⟨e(ρ, d, 1), σ⟩_φ` of Lemma 7.1.2 and Corollary 4.4.5. -/
def correction (φ : Multiset (W × ℕ)) (b : W) (d : ℕ) : ℂ :=
  if Even d then 1 else -(-1 : ℂ) ^ baseCount φ b

theorem baseCount_add_pair (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) :
    baseCount (φ + Multiset.replicate 2 (b, n)) b = baseCount φ b + 2 := by
  simp [baseCount]

/-- Adding the two blocks of `φ_GL ⊕ ᶜφ_GL^∨` does not change the correction at a length of the
same parity. -/
theorem correction_add_pair (φ : Multiset (W × ℕ)) (b : W) {n d : ℕ} (h : Even d ↔ Even n) :
    correction (φ + Multiset.replicate 2 (b, n)) b n = correction φ b d := by
  unfold correction
  rw [baseCount_add_pair, pow_add, neg_one_sq, mul_one]
  by_cases hn : Even n
  · simp only [hn, h.mpr hn, ↓reduceIte]
  · have hd : ¬Even d := fun hd => hn (h.mp hd)
    simp only [hn, hd, ↓reduceIte]

/-- The multiset of blocks `(ρ i, a i)` of a finite family of blocks. -/
def ofFamily {ι : Type*} [Fintype ι] (ρ : ι → W) (a : ι → ℕ) : Multiset (W × ℕ) :=
  Finset.univ.val.map fun i => (ρ i, a i)

theorem baseCount_ofFamily {ι : Type*} [Fintype ι] (ρ : ι → W) (a : ι → ℕ) (c : W) :
    baseCount (ofFamily ρ a) c = (Finset.univ.filter fun j => ρ j = c).card := by
  rw [baseCount, ofFamily, Multiset.map_map, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun j _ => eq_comm

theorem correction_ofFamily {ι : Type*} [Fintype ι] (ρ : ι → W) (a : ι → ℕ) (i : ι) :
    correction (ofFamily ρ a) (ρ i) (a i) =
      if Even (a i) then 1 else -(-1 : ℂ) ^ (Finset.univ.filter fun j => ρ j = ρ i).card := by
  rw [correction, baseCount_ofFamily]

/-- For a family of blocks given by weight strings, `correction` at the block `i` is the value of
the co-tempered overlap character at the generator of that block, as computed in
`Packet.GoodFamily.overlapCharacter_generator`. -/
theorem overlapCharacter_eq_correction {α ι : Type*} [Fintype ι] {D : α → α} {a : ι → ℕ}
    (S : ∀ i, Packet.WeightString D (a i)) (F : Packet.GoodFamily ι)
    (h : ∀ i j, F.iso.r i j → (S i).classes = (S j).classes) (hD : Function.Involutive D)
    (ρ : ι → α) (hρ : ∀ i, D (ρ i) = ρ i) (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i})
    (hpar : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j))) (i : ι) :
    F.overlapCharacter D (fun j => (S j).classes) h (F.centralRelations.mkQ (Packet.e i)) =
      correction (ofFamily ρ a) (ρ i) (a i) := by
  rw [correction_ofFamily]
  exact F.overlapCharacter_generator S h hD ρ hρ hm hpar i

/-! ## Neighbors -/

/-- The lengths of the blocks over the class `b`. -/
def lengths (φ : Multiset (W × ℕ)) (b : W) : Finset ℕ :=
  ((φ.filter fun x => x.1 = b).map Prod.snd).toFinset

theorem mem_lengths {φ : Multiset (W × ℕ)} {b : W} {d : ℕ} : d ∈ lengths φ b ↔ (b, d) ∈ φ := by
  simp only [lengths, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro ⟨⟨c, e⟩, ⟨hx, hb⟩, hd⟩
    simp only at hb hd
    rwa [← hb, ← hd]
  · intro h
    exact ⟨(b, d), ⟨h, rfl⟩, rfl⟩

/-- The lengths `d ≥ n` over `b`. -/
def upperLengths (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) : Finset ℕ :=
  (lengths φ b).filter (n ≤ ·)

/-- The lengths `d < n` over `b`. -/
def lowerLengths (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) : Finset ℕ :=
  (lengths φ b).filter (· < n)

/-- The upper neighbor `d₊ = min {d ≥ n | (b, d) ∈ φ}`, and zero if there is none. -/
def upperNeighbor (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) : ℕ :=
  if h : (upperLengths φ b n).Nonempty then (upperLengths φ b n).min' h else 0

/-- The lower neighbor `d₋ = max {d < n | (b, d) ∈ φ}`, and the formal length zero if there is
none. -/
def lowerNeighbor (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) : ℕ :=
  if h : (lowerLengths φ b n).Nonempty then (lowerLengths φ b n).max' h else 0

/-- The value of a pairing at `e(ρ, 1, d)`, with the formal value one at the length zero. -/
def formalValue (p : W → ℕ → ℂ) (b : W) (d : ℕ) : ℂ := if d = 0 then 1 else p b d

theorem upperLengths_nonempty_iff {φ : Multiset (W × ℕ)} {b : W} {n : ℕ} :
    (upperLengths φ b n).Nonempty ↔ ∃ d, (b, d) ∈ φ ∧ n ≤ d := by
  simp only [upperLengths, Finset.Nonempty, Finset.mem_filter, mem_lengths]

theorem lowerLengths_nonempty_iff {φ : Multiset (W × ℕ)} {b : W} {n : ℕ} :
    (lowerLengths φ b n).Nonempty ↔ ∃ d, (b, d) ∈ φ ∧ d < n := by
  simp only [lowerLengths, Finset.Nonempty, Finset.mem_filter, mem_lengths]

theorem upperNeighbor_spec {φ : Multiset (W × ℕ)} {b : W} {n : ℕ}
    (h : (upperLengths φ b n).Nonempty) :
    (b, upperNeighbor φ b n) ∈ φ ∧ n ≤ upperNeighbor φ b n ∧
      ∀ e, (b, e) ∈ φ → n ≤ e → upperNeighbor φ b n ≤ e := by
  have hm := Finset.min'_mem _ h
  simp only [upperLengths, Finset.mem_filter, mem_lengths] at hm
  have he : upperNeighbor φ b n = (upperLengths φ b n).min' h := by simp [upperNeighbor, h]
  rw [he]
  refine ⟨hm.1, hm.2, fun e he hne => Finset.min'_le _ _ ?_⟩
  simp only [upperLengths, Finset.mem_filter, mem_lengths]
  exact ⟨he, hne⟩

theorem lowerNeighbor_spec {φ : Multiset (W × ℕ)} {b : W} {n : ℕ}
    (h : (lowerLengths φ b n).Nonempty) :
    (b, lowerNeighbor φ b n) ∈ φ ∧ lowerNeighbor φ b n < n ∧
      ∀ e, (b, e) ∈ φ → e < n → e ≤ lowerNeighbor φ b n := by
  have hm := Finset.max'_mem _ h
  simp only [lowerLengths, Finset.mem_filter, mem_lengths] at hm
  have he : lowerNeighbor φ b n = (lowerLengths φ b n).max' h := by simp [lowerNeighbor, h]
  rw [he]
  refine ⟨hm.1, hm.2, fun e he hne => Finset.le_max' _ _ ?_⟩
  simp only [lowerLengths, Finset.mem_filter, mem_lengths]
  exact ⟨he, hne⟩

/-! ## The setting of Lemma 7.1.3 -/

/-- The data of Lemma 7.1.3 in good parity. The tempered parameter of `G₀` is `φ₀`, and
`φ_GL = ρ_GL ⊠ S_n` with `n = 2α + 1` is of the same type, so that the parameter of `G` is
`φ = φ₀ + 2 · (ρ_GL ⊠ S_n)`. The representation `σ₀ = π̂₀` is the Aubert dual of `π₀ ∈ Π_{ψ₀}`
and `p₀ c e = ⟨e(c, 1, e), π₀⟩_{ψ₀}`. The irreducible summands `π` of `I_P(π_GL ⊠ π₀)` are given
through their Aubert duals `σ = π̂ ∈ Π_φ` and their values `p π c e = ⟨e(c, 1, e), π⟩_ψ`. -/
structure Setting (S : DerivativeSystem.{u, v} W) where
  /-- The blocks of `φ₀`, with multiplicity. -/
  φ₀ : Multiset (W × ℕ)
  /-- The Weil class `ρ_GL`. -/
  b : W
  /-- The length `2α + 1` of `φ_GL`. -/
  n : ℕ
  n_pos : 0 < n
  len_pos : ∀ x ∈ φ₀, 0 < x.2
  /-- `φ_GL` is of the same type as `φ₀`. -/
  parity : ∀ e, (b, e) ∈ φ₀ → (Even e ↔ Even n)
  /-- The Aubert dual `σ₀ = π̂₀ ∈ Π_{φ₀}`. -/
  σ₀ : S.Rep
  param₀ : S.param σ₀ = φ₀
  /-- The values `⟨e(c, 1, e), π₀⟩_{ψ₀}`. -/
  p₀ : W → ℕ → ℂ
  /-- Lemma 7.1.2 for `ψ₀`. -/
  pairing₀ : ∀ c e, (c, e) ∈ φ₀ → p₀ c e = correction φ₀ c e * S.gen σ₀ c e
  /-- The irreducible summands of `I_P(π_M)`. -/
  Summand : Type w
  /-- The Aubert dual `σ = π̂ ∈ Π_φ` of a summand. -/
  dual : Summand → S.Rep
  param : ∀ π, S.param (dual π) = φ₀ + Multiset.replicate 2 (b, n)
  /-- The values `⟨e(c, 1, e), π⟩_ψ`. -/
  p : Summand → W → ℕ → ℂ
  /-- Lemma 7.1.2 for `ψ`. -/
  pairing : ∀ π c e, (c, e) ∈ φ₀ + Multiset.replicate 2 (b, n) →
    p π c e = correction (φ₀ + Multiset.replicate 2 (b, n)) c e * S.gen (dual π) c e
  /-- `σ ⊂ I_P(σ_GL ⊠ σ₀)`: the character of `σ` restricts to that of `σ₀`. -/
  restrict : ∀ π c e, (c, e) ∈ φ₀ → S.gen (dual π) c e = S.gen σ₀ c e
  /-- The summands are distinguished by the characters of their Aubert duals. -/
  separate : ∀ π π', (∀ c e, (c, e) ∈ φ₀ + Multiset.replicate 2 (b, n) →
    S.gen (dual π) c e = S.gen (dual π') c e) → π = π'
  /-- The highly non-tempered summands of Definition 6.4.1. -/
  IsHNT : Summand → Prop

namespace Setting
variable {S : DerivativeSystem.{u, v} W} (T : Setting.{u, v, w} S)

/-- The parameter `φ = φ₀ + 2 · (ρ_GL ⊠ S_n)` of `G`. -/
def φ : Multiset (W × ℕ) := T.φ₀ + Multiset.replicate 2 (T.b, T.n)

/-- The upper neighbor `d₊`. -/
def dUp : ℕ := upperNeighbor T.φ₀ T.b T.n

/-- The lower neighbor `d₋`, possibly the formal length zero. -/
def dLow : ℕ := lowerNeighbor T.φ₀ T.b T.n

/-- The Jacquet module occurrences in the proof of Lemma 7.1.3 for the highly non-tempered
summands, expressed through chains of highest derivatives of the Aubert duals.

* `upper`: if `d₊ > n`, the occurrence of `(ρ|·|^x)^k × ⋯ × (ρ|·|^{α+1})^k`, with
  `x = (d₊ - 1)/2` and `k` the multiplicity of `ρ ⊠ S_{d₊}`, in the Jacquet module of `σ₀`
  implies the same occurrence for `σ`. The chain has `(d₊ - n)/2` steps.
* `lower`: if there is no upper neighbor, `(ρ|·|^α)^2 × ⋯ × (ρ|·|^{y+1})^2` occurs in the Jacquet
  module of `σ`, with `y = (d₋ - 1)/2`; in case (3) the paper sets `d₋ = 1`, and the number
  `(n - d₋)/2` of steps is then `(n - 1)/2` as for the formal value zero.
* `branch`: in case (3), the two choices of `τ ↪ ρ_GL ⋊ τ₀` in Definition 6.4.1 give two
  different highly non-tempered summands. -/
structure Inputs : Prop where
  upper : ∀ π, T.IsHNT π → (∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d) → T.n < T.dUp →
    S.chain T.b T.dUp ((T.dUp - T.n) / 2) T.σ₀ ≠ none →
    S.chain T.b T.dUp ((T.dUp - T.n) / 2) (T.dual π) ≠ none
  lower : ∀ π, T.IsHNT π → ¬(∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d) →
    S.chain T.b T.n ((T.n - T.dLow) / 2) (T.dual π) ≠ none
  branch : ¬Even T.n → (∀ e, (T.b, e) ∉ T.φ₀) → ∃ π π', π ≠ π' ∧ T.IsHNT π ∧ T.IsHNT π'

theorem mem_φ {c : W} {e : ℕ} : (c, e) ∈ T.φ ↔ (c, e) ∈ T.φ₀ ∨ (c, e) = (T.b, T.n) := by
  simp only [φ, Multiset.mem_add, Multiset.mem_replicate]
  simp

theorem gl_mem : (T.b, T.n) ∈ T.φ := T.mem_φ.mpr (Or.inr rfl)

theorem mem_param (π : T.Summand) {c : W} {e : ℕ} :
    (c, e) ∈ S.param (T.dual π) ↔ (c, e) ∈ T.φ₀ ∨ (c, e) = (T.b, T.n) := by
  rw [T.param π]
  exact T.mem_φ

/-- Lemma 7.1.2 for `ψ` and `ψ₀` reduces an equality of the values of `π` at `e(ρ, 1, n)` and of
`π₀` at `e(ρ, 1, d)` to an equality of generator values of `σ` and `σ₀`. -/
theorem p_eq_of_gen (π : T.Summand) {d : ℕ} (hd : (T.b, d) ∈ T.φ₀)
    (hg : S.gen (T.dual π) T.b T.n = S.gen T.σ₀ T.b d) : T.p π T.b T.n = T.p₀ T.b d := by
  rw [T.pairing π T.b T.n T.gl_mem, T.pairing₀ T.b d hd, hg]
  congr 1
  exact correction_add_pair T.φ₀ T.b (T.parity d hd)

/-- Case (1) of Lemma 7.1.3. -/
theorem upper_sign {S : DerivativeSystem.{u, v} W} (hS : S.Criterion) (T : Setting.{u, v, w} S)
    (hI : T.Inputs) (π : T.Summand) (hπ : T.IsHNT π) (hU : ∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d) :
    T.p π T.b T.n = T.p₀ T.b T.dUp := by
  have hn := T.n_pos
  obtain ⟨hmem, hle, hmin⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hU)
  change (T.b, T.dUp) ∈ T.φ₀ at hmem
  change T.n ≤ T.dUp at hle
  change ∀ e, (T.b, e) ∈ T.φ₀ → T.n ≤ e → T.dUp ≤ e at hmin
  apply T.p_eq_of_gen π hmem
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨r, hr⟩ := (Nat.even_sub hle).mpr (T.parity _ hmem)
    have hq : (T.dUp - T.n) / 2 = r := by omega
    have hσ₀ : S.chain T.b T.dUp r T.σ₀ ≠ none := by
      refine (DerivativeSystem.chain_ne_none_iff hS T.b r T.dUp T.σ₀ (by omega) (by omega)
        (by rw [T.param₀]; exact hmem) ?_).mpr ?_
      · intro j hj hjr hm
        rw [T.param₀] at hm
        have := hmin _ hm (by omega)
        omega
      · rw [T.param₀]
        unfold ChainTest
        refine ⟨fun h => absurd h (by omega), fun _ hm => ?_⟩
        exact absurd (hmin _ hm (by omega)) (by omega)
    have hc := hI.upper π hπ hU hlt (by rw [hq]; exact hσ₀)
    rw [hq] at hc
    have ht := (DerivativeSystem.chain_ne_none_iff hS T.b r T.dUp (T.dual π) (by omega)
      (by omega) ((T.mem_param π).mpr (Or.inl hmem)) (by
        intro j hj hjr hm
        rcases (T.mem_param π).mp hm with hm | hm
        · have := hmin _ hm (by omega)
          omega
        · have := snd_eq_of_pair_eq hm
          omega)).mp hc
    unfold ChainTest at ht
    have hdn : T.dUp - 2 * r = T.n := by omega
    have h2 := ht.2 (by omega) ((T.mem_param π).mpr (Or.inr (by rw [hdn])))
    rw [hdn] at h2
    rw [← h2]
    exact T.restrict π T.b T.dUp hmem
  · rw [heq]
    exact T.restrict π T.b T.dUp hmem

/-- Case (2) of Lemma 7.1.3, including the formal length zero for even `n`. -/
theorem lower_sign {S : DerivativeSystem.{u, v} W} (hS : S.Criterion) (T : Setting.{u, v, w} S)
    (hI : T.Inputs) (π : T.Summand) (hπ : T.IsHNT π) (hU : ¬∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d)
    (hL : (∃ d, (T.b, d) ∈ T.φ₀ ∧ d < T.n) ∨ Even T.n) :
    T.p π T.b T.n = formalValue T.p₀ T.b T.dLow := by
  have hn := T.n_pos
  have hc := hI.lower π hπ hU
  have hnm : (T.b, T.n) ∈ S.param (T.dual π) := (T.mem_param π).mpr (Or.inr rfl)
  by_cases hLn : ∃ d, (T.b, d) ∈ T.φ₀ ∧ d < T.n
  · obtain ⟨hmem, hlt, hmax⟩ := lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr hLn)
    change (T.b, T.dLow) ∈ T.φ₀ at hmem
    change T.dLow < T.n at hlt
    change ∀ e, (T.b, e) ∈ T.φ₀ → e < T.n → e ≤ T.dLow at hmax
    have hpos : 0 < T.dLow := T.len_pos _ hmem
    obtain ⟨r, hr⟩ := (Nat.even_sub hlt.le).mpr (T.parity _ hmem).symm
    have hq : (T.n - T.dLow) / 2 = r := by omega
    rw [hq] at hc
    have ht := (DerivativeSystem.chain_ne_none_iff hS T.b r T.n (T.dual π) (by omega)
      (by omega) hnm (by
        intro j hj hjr hm
        rcases (T.mem_param π).mp hm with hm | hm
        · have := hmax _ hm (by omega)
          omega
        · have := snd_eq_of_pair_eq hm
          omega)).mp hc
    unfold ChainTest at ht
    have hdn : T.n - 2 * r = T.dLow := by omega
    have h2 := ht.2 (by omega) ((T.mem_param π).mpr (Or.inl (by rw [hdn]; exact hmem)))
    rw [hdn] at h2
    have hfv : formalValue T.p₀ T.b T.dLow = T.p₀ T.b T.dLow := by
      simp [formalValue, hpos.ne']
    rw [hfv]
    apply T.p_eq_of_gen π hmem
    rw [h2]
    exact T.restrict π T.b T.dLow hmem
  · have hev : Even T.n := hL.resolve_left hLn
    have hd0 : T.dLow = 0 := by
      have : ¬(lowerLengths T.φ₀ T.b T.n).Nonempty := fun h =>
        hLn (lowerLengths_nonempty_iff.mp h)
      simp [Setting.dLow, lowerNeighbor, this]
    obtain ⟨r, hr⟩ := id hev
    have hq : (T.n - T.dLow) / 2 = r := by omega
    rw [hq] at hc
    have ht := (DerivativeSystem.chain_ne_none_iff hS T.b r T.n (T.dual π) (by omega)
      (by omega) hnm (by
        intro j hj hjr hm
        rcases (T.mem_param π).mp hm with hm | hm
        · exact hLn ⟨_, hm, by omega⟩
        · have := snd_eq_of_pair_eq hm
          omega)).mp hc
    unfold ChainTest at ht
    have h1 := ht.1 (by omega)
    have hg : S.gen (T.dual π) T.b T.n = 1 :=
      (mul_self_eq_one_iff.mp (by rw [← sq]; exact hS.gen_sq _ _ _ hnm)).resolve_right h1
    have hfv : formalValue T.p₀ T.b T.dLow = 1 := by simp [formalValue, hd0]
    rw [T.pairing π T.b T.n T.gl_mem, hg, hfv]
    simp [correction, hev]

/-- Case (3) of Lemma 7.1.3: for odd `n` and no block over `ρ_GL` in `φ₀` there are exactly two
highly non-tempered summands, with the two signs. -/
theorem odd_empty {S : DerivativeSystem.{u, v} W} (hS : S.Criterion) (T : Setting.{u, v, w} S)
    (hI : T.Inputs) (hodd : ¬Even T.n) (hnone : ∀ d, (T.b, d) ∉ T.φ₀) :
    ∃ π₁ π₂, T.IsHNT π₁ ∧ T.IsHNT π₂ ∧ (∀ π, T.IsHNT π → π = π₁ ∨ π = π₂) ∧
      T.p π₁ T.b T.n = 1 ∧ T.p π₂ T.b T.n = -1 := by
  obtain ⟨π, π', hne, hπ, hπ'⟩ := hI.branch hodd hnone
  have hdet : ∀ π₁ π₂ : T.Summand,
      S.gen (T.dual π₁) T.b T.n = S.gen (T.dual π₂) T.b T.n → π₁ = π₂ := by
    intro π₁ π₂ h
    apply T.separate
    intro c e hm
    rcases T.mem_φ.mp hm with hm | hm
    · rw [T.restrict π₁ c e hm, T.restrict π₂ c e hm]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact h
  have hval : ∀ π₀ : T.Summand,
      S.gen (T.dual π₀) T.b T.n = 1 ∨ S.gen (T.dual π₀) T.b T.n = -1 := fun π₀ =>
    mul_self_eq_one_iff.mp (by
      rw [← sq]
      exact hS.gen_sq _ _ _ ((T.mem_param π₀).mpr (Or.inr rfl)))
  have h0 : baseCount T.φ₀ T.b = 0 := by
    simp only [baseCount, Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨⟨c, e⟩, hm, rfl⟩
    exact hnone e hm
  have hcorr : correction (T.φ₀ + Multiset.replicate 2 (T.b, T.n)) T.b T.n = -1 := by
    rw [correction, baseCount_add_pair, h0]
    simp [hodd]
  have hp : ∀ π₀ : T.Summand, T.p π₀ T.b T.n = -S.gen (T.dual π₀) T.b T.n := fun π₀ => by
    rw [T.pairing π₀ T.b T.n T.gl_mem, hcorr]
    ring
  have hdiff : S.gen (T.dual π) T.b T.n ≠ S.gen (T.dual π') T.b T.n := fun h => hne (hdet _ _ h)
  rcases hval π with h | h
  · have h' : S.gen (T.dual π') T.b T.n = -1 :=
      (hval π').resolve_left fun h' => hdiff (h.trans h'.symm)
    refine ⟨π', π, hπ', hπ, fun π₀ _ => ?_, by rw [hp, h', neg_neg], by rw [hp, h]⟩
    rcases hval π₀ with h₀ | h₀
    · exact Or.inr (hdet _ _ (h₀.trans h.symm))
    · exact Or.inl (hdet _ _ (h₀.trans h'.symm))
  · have h' : S.gen (T.dual π') T.b T.n = 1 :=
      (hval π').resolve_right fun h' => hdiff (h.trans h'.symm)
    refine ⟨π, π', hπ, hπ', fun π₀ _ => ?_, by rw [hp, h, neg_neg], by rw [hp, h']⟩
    rcases hval π₀ with h₀ | h₀
    · exact Or.inr (hdet _ _ (h₀.trans h'.symm))
    · exact Or.inl (hdet _ _ (h₀.trans h.symm))

end Setting

/-- AGIKMS Lemma 7.1.3 in good parity, for the highly non-tempered summands `π` of
`I_P(π_GL ⊠ π₀)`, with `T.p π T.b T.n = ⟨s_u, π⟩_ψ` for `s_u = e(ρ_GL, 1, 2α + 1)`:
(1) if `φ₀` has a block `ρ_GL ⊠ S_d` with `d ≥ 2α + 1`, then `⟨s_u, π⟩_ψ = ⟨e(ρ_GL, 1, d₊), π₀⟩`;
(2) otherwise, if it has one with `d < 2α + 1` or `2α + 1` is even, then
`⟨s_u, π⟩_ψ = ⟨e(ρ_GL, 1, d₋), π₀⟩`, read as `1` for the formal length `d₋ = 0`;
(3) otherwise there are precisely two highly non-tempered summands, with the two signs. -/
def NeighborSignStatement : Prop :=
  ∀ {W : Type u} (S : DerivativeSystem.{u, v} W), S.Criterion →
    ∀ T : Setting.{u, v, w} S, T.Inputs →
      (∀ π, T.IsHNT π → (∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d) →
          T.p π T.b T.n = T.p₀ T.b T.dUp) ∧
      (∀ π, T.IsHNT π → (¬∃ d, (T.b, d) ∈ T.φ₀ ∧ T.n ≤ d) →
          ((∃ d, (T.b, d) ∈ T.φ₀ ∧ d < T.n) ∨ Even T.n) →
          T.p π T.b T.n = formalValue T.p₀ T.b T.dLow) ∧
      (¬Even T.n → (∀ d, (T.b, d) ∉ T.φ₀) →
        ∃ π₁ π₂, T.IsHNT π₁ ∧ T.IsHNT π₂ ∧ (∀ π, T.IsHNT π → π = π₁ ∨ π = π₂) ∧
          T.p π₁ T.b T.n = 1 ∧ T.p π₂ T.b T.n = -1)

theorem neighborSign : NeighborSignStatement.{u, v, w} := by
  intro W S hS T hI
  exact ⟨fun π hπ hU => Setting.upper_sign hS T hI π hπ hU,
    fun π hπ hU hL => Setting.lower_sign hS T hI π hπ hU hL,
    fun hodd hnone => Setting.odd_empty hS T hI hodd hnone⟩

end Langlands.Endoscopy.CoTempered
