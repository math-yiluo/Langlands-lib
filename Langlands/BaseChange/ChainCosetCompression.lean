import Langlands.BaseChange.DiagonalChainCoset
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Representation.Geometric.BlockShapeCuts

/-!
# Compression of coordinate chain cosets

Let `r : Fin (m + 1) → ℤ` be antitone with values in `[0, T)`. The chain coset
`chainCoset hϖ T r k` of `Langlands.BaseChange.DiagonalChainCoset` only depends on the order
relations between the values `r_q + k` and `r_p + T c`. This module replaces `r` by the jumps of
the composition chain of its *level shape* `levelShape r` (the block shape whose blocks are the
maximal intervals on which `r` is constant), and, when the number of coordinates with
`r_p ≡ i (mod T)` is periodic in `i` with period `τ` where `T = e τ`, identifies the chain coset of
shift `ν τ` with the coset `ζ^{ν s} J0 F (blkOf (levelShape r))`, where `e s = m + 1`.

This is the passage, in Waldspurger's proof of lemma IV 3 (i), from the restriction of a lattice
chain to a diagonal block (a "generalized partition" with zero parts) to the parahoric subgroup and
rotation of that block. See the paired Markdown.
-/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

namespace ChainCosetCompression

open DiagonalChainCoset

/-! ### Level shapes -/

section Level

variable {N : ℕ}

/-- The cuts between consecutive coordinates at which `g` changes value. -/
def levelCuts (g : Fin N → ℤ) : Finset (Fin (N - 1)) :=
  Finset.univ.filter fun i : Fin (N - 1) =>
    g ⟨i, by have := i.isLt; omega⟩ ≠ g ⟨i + 1, by have := i.isLt; omega⟩

/-- The level shape of `g`: its blocks are the maximal intervals of coordinates on which `g` is
constant. -/
def levelShape (g : Fin N → ℤ) : BlockShape N :=
  (BlockShape.cutEquiv N).symm (levelCuts g)

theorem cuts_levelShape (g : Fin N → ℤ) : (levelShape g).cuts = levelCuts g :=
  (BlockShape.cutEquiv N).apply_symm_apply _

private theorem eq_of_no_cut (g : Fin N → ℤ) (a : Fin N) :
    ∀ k (h : a.val + k < N), (∀ i ∈ levelCuts g, ¬ (a.val ≤ i.val ∧ i.val < a.val + k)) →
      g a = g ⟨a + k, h⟩ := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro h hno
    have h1 : a.val + k < N := by omega
    rw [ih h1 (fun i hi hik => hno i hi ⟨hik.1, by omega⟩)]
    by_contra hne
    have hi : (⟨a.val + k, by omega⟩ : Fin (N - 1)) ∈ levelCuts g := by
      simp only [levelCuts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    exact hno _ hi ⟨by simp, by simp⟩

/-- For antitone `g`, two coordinates lie in the same block of the level shape exactly when `g`
takes the same value at them. -/
theorem blockIndex_levelShape_eq_iff {g : Fin N → ℤ} (hg : Antitone g) (a b : Fin N) :
    blockIndex (levelShape g) a = blockIndex (levelShape g) b ↔ g a = g b := by
  rw [blockIndex_eq_iff_cut_sides, cuts_levelShape]
  wlog hab : a ≤ b generalizing a b
  · rw [eq_comm, ← this b a (not_le.mp hab).le]
    exact forall₂_congr fun _ _ => Iff.comm
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + k := ⟨b.val - a.val, by omega⟩
    have := eq_of_no_cut g a k (by omega) (fun i hi hik => by
      have := (h i hi).mp hik.1
      omega)
    rw [this]
    exact congrArg g (Fin.ext hk.symm)
  · intro hgab i hi
    constructor
    · intro hai
      by_contra hbi
      push Not at hbi
      simp only [levelCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply hi
      have h1 : g ⟨i + 1, by omega⟩ ≤ g ⟨i, by omega⟩ := hg (Fin.mk_le_mk.mpr (by omega))
      have h2 : g ⟨i, by omega⟩ ≤ g a := hg (Fin.mk_le_mk.mpr hai)
      have h3 : g b ≤ g ⟨i + 1, by omega⟩ := hg (Fin.mk_le_mk.mpr (by omega))
      omega
    · intro hbi
      exact le_trans (Fin.le_iff_val_le_val.mp hab) hbi

variable {m : ℕ}

theorem compositionJump_levelShape_eq_iff {g : Fin (m + 1) → ℤ} (hg : Antitone g)
    (a b : Fin (m + 1)) :
    compositionJump (levelShape g) a = compositionJump (levelShape g) b ↔ g a = g b := by
  rw [← blockIndex_levelShape_eq_iff hg]
  exact Fin.rev_inj

theorem compositionJump_levelShape_lt_iff {g : Fin (m + 1) → ℤ} (hg : Antitone g)
    (a b : Fin (m + 1)) :
    compositionJump (levelShape g) a < compositionJump (levelShape g) b ↔ g a < g b := by
  simp only [compositionJump, Fin.rev_lt_rev]
  constructor
  · intro h
    have hba : b < a := by
      by_contra hn
      exact (not_le.mpr h) (blockIndex_monotone _ (not_lt.mp hn))
    have hne : g a ≠ g b := fun he =>
      h.ne ((blockIndex_levelShape_eq_iff hg a b).mpr he).symm
    exact lt_of_le_of_ne (hg hba.le) hne
  · intro h
    have hba : b < a := by
      by_contra hn
      exact (not_le.mpr h) (hg (not_lt.mp hn))
    have hne : blockIndex (levelShape g) b ≠ blockIndex (levelShape g) a := fun he =>
      h.ne ((blockIndex_levelShape_eq_iff hg b a).mp he).symm
    exact lt_of_le_of_ne (blockIndex_monotone _ hba.le) hne

/-- The value of `g` on the coordinates whose composition jump is `j`. -/
def levelValue (g : Fin (m + 1) → ℤ) (j : Fin (levelShape g).length) : ℤ :=
  g (compositionJump_surjective (levelShape g) j).choose

theorem levelValue_compositionJump {g : Fin (m + 1) → ℤ} (hg : Antitone g) (a : Fin (m + 1)) :
    levelValue g (compositionJump (levelShape g) a) = g a :=
  (compositionJump_levelShape_eq_iff hg _ a).mp
    (compositionJump_surjective (levelShape g) (compositionJump (levelShape g) a)).choose_spec

theorem levelValue_strictMono {g : Fin (m + 1) → ℤ} (hg : Antitone g) :
    StrictMono (levelValue g) := by
  intro j j' hjj'
  obtain ⟨a, rfl⟩ := compositionJump_surjective (levelShape g) j
  obtain ⟨b, rfl⟩ := compositionJump_surjective (levelShape g) j'
  rw [levelValue_compositionJump hg, levelValue_compositionJump hg]
  exact (compositionJump_levelShape_lt_iff hg a b).mp hjj'

end Level

/-! ### Periodic extensions and translations of `ℤ` -/

section Extension

private theorem toNat_emod_lt (x : ℤ) {L : ℕ} (hL : 0 < L) : (x % (L : ℤ)).toNat < L := by
  have h1 := Int.emod_nonneg x (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by exact_mod_cast hL : (0 : ℤ) < L)
  omega

variable {L : ℕ} (hL : 0 < L) (T : ℕ) (lv : Fin L → ℤ)

/-- The extension of `lv : Fin L → ℤ` to `ℤ` with `φ (x + L) = φ x + T`. -/
def periodicExtension (x : ℤ) : ℤ :=
  lv ⟨(x % (L : ℤ)).toNat, toNat_emod_lt x hL⟩ + T * (x / L)

theorem periodicExtension_decomp (x : ℤ) :
    ∃ (j : Fin L) (q : ℤ), x = (j : ℕ) + L * q ∧ periodicExtension hL T lv x = lv j + T * q := by
  refine ⟨⟨(x % (L : ℤ)).toNat, toNat_emod_lt x hL⟩, x / L, ?_, rfl⟩
  have h1 := Int.emod_nonneg x (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
  have h2 := Int.mul_ediv_add_emod x L
  change x = (((x % (L : ℤ)).toNat : ℕ) : ℤ) + L * (x / L)
  rw [Int.toNat_of_nonneg h1]
  linarith

theorem periodicExtension_coe (j : Fin L) : periodicExtension hL T lv ((j : ℕ) : ℤ) = lv j := by
  unfold periodicExtension
  have h1 : ((j : ℕ) : ℤ) % L = j :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
  have h2 : ((j : ℕ) : ℤ) / L = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast j.isLt)
  rw [h2, mul_zero, add_zero]
  exact congrArg lv (Fin.ext (by simp only [h1, Int.toNat_natCast]))

theorem periodicExtension_add (x : ℤ) :
    periodicExtension hL T lv (x + L) = periodicExtension hL T lv x + T := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold periodicExtension
  have h1 : (x + L) % (L : ℤ) = x % L := by
    rw [show x + (L : ℤ) = x + 1 * L by ring, Int.add_mul_emod_self_right]
  have h2 : (x + L) / (L : ℤ) = x / L + 1 := by
    rw [show x + (L : ℤ) = x + 1 * L by ring, Int.add_mul_ediv_right _ _ hL']
  have h3 : lv ⟨((x + L) % (L : ℤ)).toNat, toNat_emod_lt _ hL⟩ =
      lv ⟨(x % (L : ℤ)).toNat, toNat_emod_lt _ hL⟩ :=
    congrArg lv (Fin.ext (congrArg Int.toNat h1))
  rw [h3, h2]
  ring

theorem periodicExtension_strictMono (hlv : StrictMono lv) (h0 : ∀ j, 0 ≤ lv j)
    (hT : ∀ j, lv j < T) : StrictMono (periodicExtension hL T lv) := by
  intro x y hxy
  obtain ⟨j, q, hx, hφx⟩ := periodicExtension_decomp hL T lv x
  obtain ⟨j', q', hy, hφy⟩ := periodicExtension_decomp hL T lv y
  rw [hφx, hφy]
  have hj := j.isLt
  have hj' := j'.isLt
  have hT0 : (0 : ℤ) ≤ T := by positivity
  have hL0 : (0 : ℤ) ≤ L := by positivity
  rcases lt_trichotomy q q' with hq | hq | hq
  · have h1 := hT j
    have h2 := h0 j'
    have h3 := mul_le_mul_of_nonneg_left (show q + 1 ≤ q' by omega) hT0
    linarith
  · subst hq
    have hjj : j < j' := by
      rw [Fin.lt_def]
      have : ((j : ℕ) : ℤ) < (j' : ℕ) := by linarith
      exact_mod_cast this
    linarith [hlv hjj]
  · exfalso
    have h3 := mul_le_mul_of_nonneg_left (show q' + 1 ≤ q by omega) hL0
    have : ((j' : ℕ) : ℤ) < L := by exact_mod_cast hj'
    have : (0 : ℤ) ≤ (j : ℕ) := by positivity
    linarith

/-- Iterating a translation property. -/
theorem add_mul_of_add {φ : ℤ → ℤ} {c c' : ℤ} (h : ∀ x, φ (x + c') = φ x + c) (x j : ℤ) :
    φ (x + c' * j) = φ x + c * j := by
  refine Int.induction_on j (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · rw [show x + c' * ((i : ℤ) + 1) = (x + c' * i) + c' by ring, h, ih]
    ring
  · have h' := h (x + c' * (-(i : ℤ) - 1))
    rw [show x + c' * (-(i : ℤ) - 1) + c' = x + c' * (-(i : ℤ)) by ring, ih] at h'
    linarith

/-- A strictly monotone surjection `ℤ → ℤ` is a translation. -/
private theorem strictMono_surjective_add_one {ψ : ℤ → ℤ} (hψ : StrictMono ψ)
    (hs : Function.Surjective ψ) (x : ℤ) : ψ (x + 1) = ψ x + 1 := by
  have h1 : ψ x < ψ (x + 1) := hψ (lt_add_one x)
  obtain ⟨y, hy⟩ := hs (ψ x + 1)
  have hxy : x < y := hψ.lt_iff_lt.mp (by rw [hy]; exact lt_add_one _)
  have h2 : ψ (x + 1) ≤ ψ y := hψ.monotone (by omega)
  omega

/-- If the range of a strictly monotone `φ : ℤ → ℤ` is invariant under translation by `c`, then
`φ` intertwines some translation with translation by `c`. -/
theorem exists_translate {φ : ℤ → ℤ} (hφ : StrictMono φ) {c : ℤ}
    (hc : ∀ y, y ∈ Set.range φ ↔ y + c ∈ Set.range φ) : ∃ c', ∀ x, φ (x + c') = φ x + c := by
  have hmem : ∀ x, φ x + c ∈ Set.range φ := fun x => (hc (φ x)).mp ⟨x, rfl⟩
  choose ψ hψ using hmem
  have hψmono : StrictMono ψ := by
    intro x y hxy
    apply hφ.lt_iff_lt.mp
    rw [hψ, hψ]
    linarith [hφ hxy]
  have hψsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, hx⟩ := (hc (φ z - c)).mpr (by rw [sub_add_cancel]; exact ⟨z, rfl⟩)
    refine ⟨x, hφ.injective ?_⟩
    rw [hψ, hx, sub_add_cancel]
  have hlin : ∀ x, ψ x = x + ψ 0 := by
    intro x
    refine Int.induction_on x (by simp) (fun i ih => ?_) (fun i ih => ?_)
    · rw [strictMono_surjective_add_one hψmono hψsurj, ih]
      ring
    · have := strictMono_surjective_add_one hψmono hψsurj (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      linarith
  refine ⟨ψ 0, fun x => ?_⟩
  rw [← hψ x, hlin x]

end Extension

/-! ### Chain cosets under an order-preserving relabelling of the jumps -/

section Relabel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

theorem matBound_iff_of_strictMono {n : ℕ} {T L : ℕ} {r r' : Fin n → ℤ} {d d' : ℤ}
    {φ : ℤ → ℤ} (hφ : StrictMono φ) (hr : ∀ p, r p = φ (r' p))
    (hT : ∀ x c, φ (x + L * c) = φ x + T * c) (hd : ∀ x, φ (x + d') = φ x + d)
    (X : Matrix (Fin n) (Fin n) F) :
    MatBound hϖ T r d X ↔ MatBound hϖ L r' d' X := by
  unfold MatBound
  refine forall₂_congr fun p q => imp_congr_right fun _ => ?_
  rw [hr q, hr p, ← hd, ← hT, hφ.le_iff_le]

/-- **Relabelling the jumps.** If `r = φ ∘ r'` for a strictly monotone `φ : ℤ → ℤ` with
`φ (x + L) = φ x + T` and `φ (x + k') = φ x + k`, then the chain coset of `(T, r, k)` is that of
`(L, r', k')`. -/
theorem chainCoset_eq_of_strictMono {n : ℕ} {T L : ℕ} {r r' : Fin n → ℤ} {k k' : ℤ}
    {φ : ℤ → ℤ} (hφ : StrictMono φ) (hr : ∀ p, r p = φ (r' p))
    (hL : ∀ x, φ (x + L) = φ x + T) (hk : ∀ x, φ (x + k') = φ x + k) :
    chainCoset hϖ T r k = chainCoset hϖ L r' k' := by
  have hT : ∀ x c, φ (x + L * c) = φ x + T * c := add_mul_of_add hL
  have hk' : ∀ x, φ (x + -k') = φ x + -k := fun x => by
    have := hk (x + -k')
    rw [neg_add_cancel_right] at this
    linarith
  ext x
  exact and_congr (matBound_iff_of_strictMono hϖ hφ hr hT hk _)
    (matBound_iff_of_strictMono hϖ hφ hr hT hk' _)

end Relabel

/-! ### Antitone jumps with periodic value counts -/

section Count

variable {N : ℕ} (r : Fin N → ℤ)

/-- The number of coordinates `a` with `v ≤ r a`. -/
def upperCount (v : ℤ) : ℕ := (Finset.univ.filter fun a : Fin N => v ≤ r a).card

/-- The number of coordinates `a` with `r a = u`. -/
def valueCount (u : ℤ) : ℕ := (Finset.univ.filter fun a : Fin N => r a = u).card

/-- The sum of the counts `jumpCount T r i` over one period `0 ≤ i < τ`. -/
def periodCount (T τ : ℕ) : ℕ := ∑ i ∈ Finset.range τ, jumpCount T r i

theorem lt_upperCount_iff (hr : Antitone r) (v : ℤ) (a : Fin N) :
    a.val < upperCount r v ↔ v ≤ r a := by
  constructor
  · intro h
    by_contra hva
    push Not at hva
    have hsub : (Finset.univ.filter fun b : Fin N => v ≤ r b) ⊆ Finset.Iio a := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [Finset.mem_Iio]
      by_contra hba
      push Not at hba
      exact absurd (le_trans hb (hr hba)) (not_le.mpr hva)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    unfold upperCount at h
    omega
  · intro h
    have hsub : Finset.Iic a ⊆ (Finset.univ.filter fun b : Fin N => v ≤ r b) := by
      intro b hb
      rw [Finset.mem_Iic] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans h (hr hb)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold upperCount
    omega

theorem upperCount_anti {v w : ℤ} (hvw : v ≤ w) : upperCount r w ≤ upperCount r v := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact le_trans hvw ha

theorem upperCount_eq_succ (v : ℤ) :
    upperCount r v = upperCount r (v + 1) + valueCount r v := by
  unfold upperCount valueCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega

theorem upperCount_eq_add_sum (v : ℤ) (w : ℕ) :
    upperCount r v = upperCount r (v + w) + ∑ i ∈ Finset.range w, valueCount r (v + i) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [ih, Finset.sum_range_succ, upperCount_eq_succ r (v + w),
      show v + ((w + 1 : ℕ) : ℤ) = v + w + 1 by push_cast; ring]
    omega

theorem valueCount_eq_jumpCount {T : ℕ} (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T) {u : ℤ}
    (hu0 : 0 ≤ u) (huT : u < T) : valueCount r u = jumpCount T r u := by
  unfold valueCount jumpCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    simp
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]
      constructor <;> linarith [h0 a, hT a])
    linarith

theorem jumpCount_add_period (T : ℕ) (y : ℤ) : jumpCount T r (y + T) = jumpCount T r y := by
  unfold jumpCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show y + (T : ℤ) - r a = (y - r a) + T by ring]
  exact dvd_add_self_right

theorem window_const {T τ : ℕ} (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) (v : ℤ) :
    ∑ i ∈ Finset.range τ, jumpCount T r (v + i) = periodCount r T τ := by
  have hstep : ∀ v : ℤ, ∑ i ∈ Finset.range τ, jumpCount T r (v + 1 + i) =
      ∑ i ∈ Finset.range τ, jumpCount T r (v + i) := by
    intro v
    have h1 := Finset.sum_range_succ (fun i : ℕ => jumpCount T r (v + i)) τ
    have h2 := Finset.sum_range_succ' (fun i : ℕ => jumpCount T r (v + i)) τ
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h1 h2
    rw [hper v] at h1
    have h3 : ∀ i : ℕ, v + ((i : ℤ) + 1) = v + 1 + i := fun i => by ring
    simp only [h3] at h2
    omega
  unfold periodCount
  refine Int.induction_on v (by simp) (fun j ih => ?_) (fun j ih => ?_)
  · rw [hstep]
    exact ih
  · have := hstep (-(j : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this]
    exact ih

theorem upperCount_window {T τ : ℕ} (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    ∀ (j : ℕ) (v : ℤ), 0 ≤ v → v + (j : ℤ) * τ ≤ T →
      upperCount r v = upperCount r (v + (j : ℤ) * τ) + j * periodCount r T τ := by
  intro j
  induction j with
  | zero => intro v _ _; simp
  | succ j ih =>
    intro v hv hvT
    have hτ0 : (0 : ℤ) ≤ τ := by positivity
    have hj0 : (0 : ℤ) ≤ (j : ℤ) * τ := by positivity
    push_cast at hvT
    have hstep := upperCount_eq_add_sum r v τ
    have hsum : ∑ i ∈ Finset.range τ, valueCount r (v + i) = periodCount r T τ := by
      rw [← window_const r hper v]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : (i : ℤ) < τ := by exact_mod_cast Finset.mem_range.mp hi
      exact valueCount_eq_jumpCount r h0 hT (by positivity) (by nlinarith)
    have hih := ih (v + τ) (by linarith) (by linarith)
    rw [hstep, hsum, hih, show v + (τ : ℤ) + (j : ℤ) * τ = v + ((j + 1 : ℕ) : ℤ) * τ by
      push_cast; ring]
    ring

/-- **Shifting sorted periodic values.** Let `r` be antitone with values in `[0, T)`, `T = e τ`,
and let the number of coordinates with `r_p ≡ i (mod T)` be `τ`-periodic in `i`. With `s` the
number of coordinates in one period, `e s = N`, and moving `s` coordinates to the right lowers
`r` by `τ`, or raises it by `T - τ` when the move wraps around. -/
theorem shift_of_periodic (hr : Antitone r) {T τ e : ℕ} (hTe : T = e * τ) (hN : 0 < N)
    (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    e * periodCount r T τ = N ∧
      (∀ a : Fin N, ∀ h : a.val + periodCount r T τ < N,
        r ⟨a + periodCount r T τ, h⟩ = r a - τ) ∧
      (∀ a : Fin N, N ≤ a.val + periodCount r T τ →
        ∀ h : a.val + periodCount r T τ - N < N,
          r ⟨a + periodCount r T τ - N, h⟩ = r a - τ + T) := by
  have hW := upperCount_window r h0 hT hper
  set S := periodCount r T τ with hS
  have hG0 : upperCount r 0 = N := by
    unfold upperCount
    rw [Finset.filter_true_of_mem (fun a _ => h0 a), Finset.card_univ, Fintype.card_fin]
  have hGT : upperCount r T = 0 := by
    unfold upperCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _
    exact not_le.mpr (hT a)
  have hTz : (T : ℤ) = (e : ℤ) * τ := by rw [hTe]; push_cast; ring
  have heS : e * S = N := by
    have := hW e 0 le_rfl (by rw [zero_add, ← hTz])
    rw [zero_add, ← hTz, hGT, hG0] at this
    omega
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, zero_mul] at heS
      omega
    · exact h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hS' : e' * S + S = N := by rw [← heS]; ring
  have hτT : (τ : ℤ) + (e' : ℤ) * τ = T := by rw [hTz]; push_cast; ring
  have hτ0 : (0 : ℤ) ≤ τ := by positivity
  have he'0 : (0 : ℤ) ≤ (e' : ℤ) * τ := by positivity
  -- `upperCount r τ = N - S`
  have hGτ : upperCount r τ + S = N := by
    have := hW 1 0 le_rfl (by push_cast; linarith)
    simp only [Nat.cast_one, one_mul, zero_add] at this
    omega
  refine ⟨heS, ?_, ?_⟩
  · intro a h
    set v := r a with hv
    have hav : a.val < upperCount r v := (lt_upperCount_iff r hr v a).mpr le_rfl
    have hav1 : ¬ a.val < upperCount r (v + 1) := fun h' =>
      absurd ((lt_upperCount_iff r hr _ a).mp h') (by omega)
    by_cases hvτ : (τ : ℤ) ≤ v
    · have hA := hW 1 (v - τ) (by linarith) (by push_cast; linarith [hT a])
      have hB := hW 1 (v - τ + 1) (by linarith) (by push_cast; linarith [hT a])
      simp only [Nat.cast_one, one_mul] at hA hB
      rw [sub_add_cancel] at hA
      rw [show v - (τ : ℤ) + 1 + τ = v + 1 by ring] at hB
      have hlo : v - τ ≤ r ⟨a + S, h⟩ :=
        (lt_upperCount_iff r hr _ _).mp (by simp only; omega)
      have hhi : ¬ v - τ + 1 ≤ r ⟨a + S, h⟩ := fun h' => by
        have := (lt_upperCount_iff r hr _ _).mpr h'
        simp only at this
        omega
      omega
    · exfalso
      have := upperCount_anti r (show v + 1 ≤ τ by omega)
      omega
  · intro a hwrap h
    set v := r a with hv
    have hav : a.val < upperCount r v := (lt_upperCount_iff r hr v a).mpr le_rfl
    have hav1 : ¬ a.val < upperCount r (v + 1) := fun h' =>
      absurd ((lt_upperCount_iff r hr _ a).mp h') (by omega)
    by_cases hvτ : (τ : ℤ) ≤ v
    · exfalso
      have := upperCount_anti r hvτ
      omega
    · push Not at hvτ
      have hA := hW e' v (h0 a) (by linarith)
      have hB := hW e' (v + 1) (by linarith [h0 a]) (by linarith)
      have hlo : v - τ + T ≤ r ⟨a + S - N, h⟩ := by
        apply (lt_upperCount_iff r hr _ _).mp
        rw [show v - (τ : ℤ) + T = v + (e' : ℤ) * τ by linarith]
        simp only
        omega
      have hhi : ¬ v - τ + T + 1 ≤ r ⟨a + S - N, h⟩ := fun h' => by
        have := (lt_upperCount_iff r hr _ _).mpr h'
        rw [show v - (τ : ℤ) + T + 1 = v + 1 + (e' : ℤ) * τ by linarith] at this
        simp only at this
        omega
      omega

/-- If the counts are periodic under `k` (and, always, under `T`), they are periodic under
`gcd(k, T)`. -/
theorem jumpCount_periodic_gcd {T : ℕ} {k : ℤ}
    (hk : ∀ y, jumpCount T r (y + k) = jumpCount T r y) (y : ℤ) :
    jumpCount T r (y + Int.gcd k T) = jumpCount T r y := by
  let P : AddSubgroup ℤ :=
    { carrier := {c | ∀ y, jumpCount T r (y + c) = jumpCount T r y}
      zero_mem' := fun y => by simp
      add_mem' := fun {a b} ha hb y => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha y => by
        simp only [Set.mem_ofPred_eq] at ha
        have := ha (y + -a)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  have hkP : k ∈ P := hk
  have hTP : (T : ℤ) ∈ P := jumpCount_add_period r T
  have hg : (Int.gcd k T : ℤ) ∈ P := by
    rw [Int.gcd_eq_gcd_ab]
    refine P.add_mem ?_ ?_
    · rw [mul_comm, ← smul_eq_mul]
      exact P.zsmul_mem hkP _
    · rw [mul_comm, ← smul_eq_mul]
      exact P.zsmul_mem hTP _
  exact hg y

end Count

/-! ### Compression -/

section Compression

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

variable {m : ℕ}

private theorem length_levelShape_pos (g : Fin (m + 1) → ℤ) : 0 < (levelShape g).length :=
  (blockIndex (levelShape g) 0).pos

/-- **Compression of antitone jumps.** Let `r : Fin (m + 1) → ℤ` be antitone with values in
`[0, T)`, where `T = e τ`, and let the counts `jumpCount T r` be `τ`-periodic. Then, with
`C = levelShape r`, there are `s` and `τ'` with `e s = m + 1`, `C.length = e τ'`, `C`
shift-periodic with translation `s` and block shift `τ'`, and for every `ν` the chain coset of
`(T, r, ν τ)` is the chain coset of the jumps of the composition chain of `C` with shift `ν τ'`. -/
theorem compression {r : Fin (m + 1) → ℤ} (hr : Antitone r) {T τ e : ℕ} (hTe : T = e * τ)
    (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    ∃ s τ' : ℕ, s ≤ m + 1 ∧ e * s = m + 1 ∧ (levelShape r).length = e * τ' ∧
      IsShiftPeriodic (levelShape r) s τ' ∧
      ∀ ν : ℤ, chainCoset hϖ T r (ν * τ) =
        chainCoset hϖ (levelShape r).length (compositionJumps (levelShape r)) (ν * τ') := by
  set C := levelShape r with hC
  have hL := length_levelShape_pos r
  set L := C.length with hLdef
  set φ := periodicExtension hL T (levelValue r) with hφdef
  have hlv0 : ∀ j, 0 ≤ levelValue r j := fun j => h0 _
  have hlvT : ∀ j, levelValue r j < T := fun j => hT _
  have hφmono : StrictMono φ :=
    periodicExtension_strictMono hL T _ (levelValue_strictMono hr) hlv0 hlvT
  have hφL : ∀ x, φ (x + L) = φ x + T := periodicExtension_add hL T _
  have hφr : ∀ a, r a = φ (compositionJumps C a) := fun a => by
    change r a = periodicExtension hL T (levelValue r) ((compositionJump C a : ℕ) : ℤ)
    rw [periodicExtension_coe, levelValue_compositionJump hr]
  have hφLc : ∀ x c, φ (x + L * c) = φ x + T * c := add_mul_of_add hφL
  -- the range of `φ`
  have hrange : ∀ y, y ∈ Set.range φ ↔ ∃ a, (T : ℤ) ∣ y - r a := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, q, hx, hφx⟩ := periodicExtension_decomp hL T (levelValue r) x
      obtain ⟨a, rfl⟩ := compositionJump_surjective C j
      refine ⟨a, q, ?_⟩
      change periodicExtension hL T (levelValue r) x - r a = T * q
      rw [hφx, levelValue_compositionJump hr]
      ring
    · rintro ⟨a, c, hc⟩
      refine ⟨compositionJumps C a + L * c, ?_⟩
      rw [hφLc, ← hφr]
      linarith
  have hcount_pos : ∀ y, (∃ a, (T : ℤ) ∣ y - r a) ↔ 0 < jumpCount T r y := by
    intro y
    unfold jumpCount
    rw [Finset.card_pos]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simp [ha]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa using ha⟩
  have hinv : ∀ y, y ∈ Set.range φ ↔ y + τ ∈ Set.range φ := by
    intro y
    rw [hrange, hrange, hcount_pos, hcount_pos, hper]
  obtain ⟨τ'', hτ''⟩ := exists_translate hφmono hinv
  have hτe : ∀ x, φ (x + τ'' * e) = φ x + T := fun x => by
    rw [add_mul_of_add hτ'' x e, hTe]
    push_cast
    ring
  have hLτ : τ'' * e = L := by
    have h1 := hτe 0
    rw [← hφL 0] at h1
    have := hφmono.injective h1
    linarith
  -- shift data
  have hN : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨heS, hshift, hwrap⟩ := shift_of_periodic r hr hTe hN h0 hT hper
  set s := periodCount r T τ with hs
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, zero_mul] at heS
      omega
    · exact h
  have hτ''0 : 0 ≤ τ'' := by
    by_contra hneg
    push Not at hneg
    have : τ'' * (e : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast he)
    have : (0 : ℤ) < L := by exact_mod_cast hL
    linarith
  obtain ⟨τ', rfl⟩ : ∃ τ' : ℕ, τ'' = τ' := ⟨τ''.toNat, (Int.toNat_of_nonneg hτ''0).symm⟩
  have hsle : s ≤ m + 1 := by
    rw [← heS]
    exact Nat.le_mul_of_pos_left s he
  have hjump : ∀ a, compositionJumps C a = (L : ℤ) - 1 - (blockIndex C a : ℕ) := fun a =>
    coe_compositionJump C a
  have hback : ∀ x, φ (x + -(τ' : ℤ)) = φ x - τ := fun x => by
    have := hτ'' (x + -(τ' : ℤ))
    rw [neg_add_cancel_right] at this
    linarith
  refine ⟨s, τ', hsle, heS, ?_, ⟨?_, ?_⟩, ?_⟩
  · have : ((τ' : ℕ) : ℤ) * e = L := hLτ
    have : τ' * e = L := by exact_mod_cast this
    rw [← this, mul_comm]
  · intro k h
    have h1 := hshift k h
    rw [hφr, hφr, ← hback] at h1
    have h2 := hφmono.injective h1
    rw [hjump, hjump] at h2
    omega
  · intro k hk h'
    have h1 := hwrap k hk h'
    rw [hφr, hφr, show φ (compositionJumps C k) - τ + T =
      φ (compositionJumps C k + -(τ' : ℤ)) + T by rw [hback], ← hφL] at h1
    have h2 := hφmono.injective h1
    rw [hjump, hjump] at h2
    omega
  · intro ν
    refine chainCoset_eq_of_strictMono hϖ hφmono hφr hφL (fun x => ?_)
    rw [mul_comm ν, mul_comm ν, add_mul_of_add hτ'' x ν]

/-- The chain coset of `(T, r, ν τ)` as a coset of the parahoric subgroup of the level shape,
under the hypotheses of `compression`. -/
theorem mem_chainCoset_iff_rotation {r : Fin (m + 1) → ℤ} (hr : Antitone r) {T τ e : ℕ}
    (hTe : T = e * τ) (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    ∃ s : ℕ, e * s = m + 1 ∧ ∀ (ν : ℤ) (x : GeneralLinear (m + 1) F),
      x ∈ chainCoset hϖ T r (ν * τ) ↔
        (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf (levelShape r)) := by
  obtain ⟨s, τ', hs, heS, -, hper', hcc⟩ := compression hϖ hr hTe h0 hT hper
  refine ⟨s, heS, fun ν x => ?_⟩
  rw [hcc ν, rotation_inv_mul_mem_J0_iff hϖ (levelShape r) hs hper' ν x]

end Compression

/-! ### Restricted jumps of minimal representatives -/

/-- If `IsMinimalRepresentative B C w` (`w` is increasing on the blocks of `B` and `w⁻¹` on the
blocks of `C`, so `w` is the minimal representative of its double coset in `W_C \ S_n / W_B`), the
jumps of the composition chain of `C`, pulled back by `w` and restricted to a block of `B`, are
antitone with values in `[0, C.length)`. -/
theorem antitone_restrictedJumps {m : ℕ} {B C : BlockShape (m + 1)} {w : Equiv.Perm (Fin (m + 1))}
    (hw : IsMinimalRepresentative B C w) (i : Fin B.length) :
    Antitone (fun a => compositionJumps C (w (B.index i a))) ∧
      ∀ a, 0 ≤ compositionJumps C (w (B.index i a)) ∧
        compositionJumps C (w (B.index i a)) < C.length := by
  refine ⟨fun a b hab => ?_, fun a => ⟨?_, ?_⟩⟩
  rotate_left
  · show (0 : ℤ) ≤ ((compositionJump C (w (B.index i a)) : ℕ) : ℤ)
    positivity
  · show ((compositionJump C (w (B.index i a)) : ℕ) : ℤ) < C.length
    exact_mod_cast (compositionJump C (w (B.index i a))).isLt
  have hmono : w (B.index i a) ≤ w (B.index i b) := (hw.1 i).monotone hab
  have h := blockIndex_monotone C hmono
  simp only [compositionJumps, compositionJump]
  exact_mod_cast Fin.rev_le_rev.mpr h

end ChainCosetCompression

universe u

open ChainCosetCompression DiagonalChainCoset

/-- **Compression of coordinate chain cosets.**

* For antitone `g : Fin N → ℤ`, two coordinates lie in the same block of the level shape
  `levelShape g` exactly when `g` takes the same value at them.
* If the counts `jumpCount T r` (the number of coordinates with `r_p ≡ i (mod T)`) are invariant
  under translation by `k`, they are invariant under translation by `gcd(k, T)`.
* If `IsMinimalRepresentative B C w` (`w` is increasing on the blocks of `B` and `w⁻¹` on the
  blocks of `C`, so `w` is the minimal representative of its double coset in `W_C \ S_n / W_B`),
  the jumps of the composition chain of `C`, pulled back by `w` and restricted to a block of `B`,
  are antitone with values in `[0, C.length)`.

Let `F` be a nonarchimedean local field with uniformizer `ϖ`.

* If `r = φ ∘ r'` for a strictly monotone `φ : ℤ → ℤ` with `φ (x + L) = φ x + T` and
  `φ (x + k') = φ x + k`, the chain coset of `(T, r, k)` equals that of `(L, r', k')`.
* Let `r : Fin (m + 1) → ℤ` be antitone with values in `[0, T)`, where `T = e τ`, and let the
  counts `jumpCount T r` be `τ`-periodic. Then there are `s ≤ m + 1` and `τ'` with `e s = m + 1`,
  `(levelShape r).length = e τ'` and `levelShape r` shift-periodic with translation `s` and block
  shift `τ'`, such that for every `ν` the chain coset of `(T, r, ν τ)` is the chain coset of the
  jumps of the composition chain of `levelShape r` with shift `ν τ'`, and it is the coset
  `ζ^{ν s} J0 F (blkOf (levelShape r))`, where `ζ = iwahoriRotation hϖ m`. -/
def ChainCosetCompressionStatement : Prop :=
  (∀ {N : ℕ} {g : Fin N → ℤ}, Antitone g → ∀ a b : Fin N,
    blockIndex (levelShape g) a = blockIndex (levelShape g) b ↔ g a = g b) ∧
  (∀ {N T : ℕ} (r : Fin N → ℤ) {k : ℤ}, (∀ y, jumpCount T r (y + k) = jumpCount T r y) →
    ∀ y, jumpCount T r (y + Int.gcd k T) = jumpCount T r y) ∧
  (∀ {m : ℕ} {B C : BlockShape (m + 1)} {w : Equiv.Perm (Fin (m + 1))},
    IsMinimalRepresentative B C w → ∀ i : Fin B.length,
      Antitone (fun a => compositionJumps C (w (B.index i a))) ∧
        ∀ a, 0 ≤ compositionJumps C (w (B.index i a)) ∧
          compositionJumps C (w (B.index i a)) < C.length) ∧
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ),
    (∀ {n T L : ℕ} {r r' : Fin n → ℤ} {k k' : ℤ} {φ : ℤ → ℤ}, StrictMono φ →
      (∀ p, r p = φ (r' p)) → (∀ x, φ (x + L) = φ x + T) → (∀ x, φ (x + k') = φ x + k) →
        chainCoset hϖ T r k = chainCoset hϖ L r' k') ∧
    ∀ {m : ℕ} {r : Fin (m + 1) → ℤ}, Antitone r → ∀ {T τ e : ℕ}, T = e * τ →
      (∀ a, 0 ≤ r a) → (∀ a, r a < T) → (∀ y, jumpCount T r (y + τ) = jumpCount T r y) →
        ∃ s τ' : ℕ, s ≤ m + 1 ∧ e * s = m + 1 ∧ (levelShape r).length = e * τ' ∧
          IsShiftPeriodic (levelShape r) s τ' ∧
          (∀ ν : ℤ, chainCoset hϖ T r (ν * τ) =
            chainCoset hϖ (levelShape r).length (compositionJumps (levelShape r)) (ν * τ')) ∧
          ∀ (ν : ℤ) (x : GeneralLinear (m + 1) F), x ∈ chainCoset hϖ T r (ν * τ) ↔
            (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf (levelShape r))

theorem chainCosetCompression : ChainCosetCompressionStatement.{u} := by
  refine ⟨fun hg a b => blockIndex_levelShape_eq_iff hg a b,
    fun r _ hk y => jumpCount_periodic_gcd r hk y,
    fun hw i => antitone_restrictedJumps hw i, fun F _ _ _ _ ϖ hϖ => ⟨?_, ?_⟩⟩
  · exact fun hφ hr hL hk => chainCoset_eq_of_strictMono hϖ hφ hr hL hk
  · intro m r hr T τ e hTe h0 hT hper
    obtain ⟨s, τ', hs, heS, hlen, hper', hcc⟩ := compression hϖ hr hTe h0 hT hper
    refine ⟨s, τ', hs, heS, hlen, hper', hcc, fun ν x => ?_⟩
    rw [hcc ν, rotation_inv_mul_mem_J0_iff hϖ (levelShape r) hs hper' ν x]

end Langlands.BaseChange
