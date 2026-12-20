import Langlands.Representation.Classification.Segments

/-!
# Segment combinatorics of highly non-tempered summands

The multisegments of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3),
§6.4, Definition 6.4.1. For a unitary supercuspidal `ρ` of `GL_d(E)` and integers
`a = 2α + 1`, `b = 2β + 1`:

* `κ ∈ {1, 1/2}` is the number with `β - κ ∈ ℤ` (`kappa`);
* `[c - α, c + α]_ρ` is the segment of length `a` centred at `c`, whose special
  representation is `Δ([-α, α]_ρ) |·|^c` (`centeredSegment`);
* `m_GL = [-α+β, α+β]_ρ + [-α+β-1, α+β-1]_ρ + ⋯ + [-α-β, α-β]_ρ` is the multisegment
  of the standard module `I(m_GL)` of `π_GL` (`glMultisegment`);
* `m = m₀ + 2[-α+β, α+β]_ρ + 2[-α+β-1, α+β-1]_ρ + ⋯ + 2[-α+κ, α+κ]_ρ` is the
  multisegment of Definition 6.4.1 (`multisegment`).
-/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.HighlyNonTempered

open PadicField.TopologicalData

universe uV uF

/-- The number `α = (a - 1)/2`, so that `a = 2α + 1`. -/
def halfSpan (a : ℕ+) : ℝ := (((a : ℕ) : ℝ) - 1) / 2

/-- The number `κ ∈ {1, 1/2}` with `β - κ ∈ ℤ` for `β = (b - 1)/2`: `κ = 1/2` when
`b` is even and `κ = 1` when `b` is odd. -/
def kappa (b : ℕ+) : ℝ := if Even (b : ℕ) then 1 / 2 else 1

theorem kappa_of_even {b : ℕ+} (hb : Even (b : ℕ)) : kappa b = 1 / 2 := by
  simp [kappa, hb]

theorem kappa_of_odd {b : ℕ+} (hb : Odd (b : ℕ)) : kappa b = 1 := by
  simp [kappa, Nat.not_even_iff_odd.mpr hb]

theorem kappa_eq_one_or_eq_half (b : ℕ+) : kappa b = 1 ∨ kappa b = 1 / 2 := by
  unfold kappa
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem kappa_pos (b : ℕ+) : 0 < kappa b := by
  unfold kappa
  split_ifs <;> norm_num

/-- `β - κ = ⌊b/2⌋ - 1`. -/
theorem halfSpan_sub_kappa (b : ℕ+) :
    halfSpan b - kappa b = (((b : ℕ) / 2 : ℕ) : ℝ) - 1 := by
  rcases Nat.even_or_odd' (b : ℕ) with ⟨k, hk | hk⟩
  · have he : Even (b : ℕ) := ⟨k, by omega⟩
    have hd : (b : ℕ) / 2 = k := by omega
    rw [kappa_of_even he, hd, halfSpan, hk]
    push_cast
    ring
  · have ho : Odd (b : ℕ) := ⟨k, hk⟩
    have hd : (b : ℕ) / 2 = k := by omega
    rw [kappa_of_odd ho, hd, halfSpan, hk]
    push_cast
    ring

/-- `β - κ` is an integer. -/
theorem exists_int_halfSpan_sub_kappa (b : ℕ+) : ∃ k : ℤ, halfSpan b - kappa b = k :=
  ⟨(((b : ℕ) / 2 : ℕ) : ℤ) - 1, by
    rw [halfSpan_sub_kappa, Int.cast_sub, Int.cast_natCast, Int.cast_one]⟩

/-- `κ` is the only element of `{1, 1/2}` whose difference with `β` is an integer. -/
theorem eq_kappa_of_sub_int {b : ℕ+} {x : ℝ} (hx : x = 1 ∨ x = 1 / 2)
    (h : ∃ k : ℤ, halfSpan b - x = k) : x = kappa b := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := exists_int_halfSpan_sub_kappa b
  have hd : kappa b - x = ((k - k' : ℤ) : ℝ) := by push_cast; linarith
  rcases hx with rfl | rfl <;> rcases kappa_eq_one_or_eq_half b with h1 | h1 <;>
    rw [h1] at hd ⊢
  · have : ((2 * (k - k') : ℤ) : ℝ) = -1 := by push_cast; linarith
    have : 2 * (k - k') = -1 := by exact_mod_cast this
    omega
  · have : ((2 * (k - k') : ℤ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * (k - k') = 1 := by exact_mod_cast this
    omega

/-- For a natural number `j`, `β - j ≥ κ` exactly when `j < ⌊b/2⌋`: the numbers
`β, β - 1, …, κ` are `β - j` for `j < ⌊b/2⌋`. -/
theorem kappa_le_halfSpan_sub_iff (b : ℕ+) (j : ℕ) :
    kappa b ≤ halfSpan b - j ↔ j < (b : ℕ) / 2 := by
  have h := halfSpan_sub_kappa b
  constructor
  · intro hj
    have : ((j + 1 : ℕ) : ℝ) ≤ (((b : ℕ) / 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro hj
    have : ((j + 1 : ℕ) : ℝ) ≤ (((b : ℕ) / 2 : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    linarith

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The segment `[c - α, c + α]_ρ = {ρ|·|^(c-α), …, ρ|·|^(c+α)}` of length `a = 2α + 1`
centred at `c`. Its special representation is `Δ([-α, α]_ρ) |·|^c`. -/
def centeredSegment (ρ : CuspidalDatum.{uV, uF} T) (a : ℕ+) (c : ℝ) : Segment.{uV, uF} T where
  base := ρ.twist (c - halfSpan a)
  length := a
  length_pos := a.pos

section CenteredSegment

variable (ρ : CuspidalDatum.{uV, uF} T) (a : ℕ+) (c : ℝ)

@[simp]
theorem centeredSegment_length : (centeredSegment ρ a c).length = a := rfl

@[simp]
theorem centeredSegment_rank : (centeredSegment ρ a c).rank = ρ.rank := rfl

theorem centeredSegment_degree : (centeredSegment ρ a c).degree = a * ρ.rank := rfl

theorem centeredSegment_base : (centeredSegment ρ a c).base = ρ.twist (c - halfSpan a) := rfl

/-- The end of `[c - α, c + α]_ρ` is `ρ|·|^(c+α)`. -/
theorem centeredSegment_last : (centeredSegment ρ a c).last = ρ.twist (c + halfSpan a) := by
  simp only [Segment.last, Segment.member, centeredSegment, CuspidalDatum.twist_twist]
  congr 1
  rw [Nat.cast_sub (show 1 ≤ (a : ℕ) from a.pos), halfSpan]
  push_cast
  ring

/-- Twisting by `|·|^s` moves the centre by `s`. -/
theorem twist_centeredSegment (s : ℝ) :
    (centeredSegment ρ a c).twist s = centeredSegment ρ a (s + c) := by
  simp only [Segment.twist, centeredSegment, CuspidalDatum.twist_twist]
  congr 2
  ring

/-- The midpoint twist `|·|^((m-1)/2)` of the base of a segment of length `m` (the
normalization of `Classification.SquareIntegrableSegmentParameter`) is `ρ|·|^c` for
`[c - α, c + α]_ρ`. -/
theorem centeredSegment_midpoint :
    ((centeredSegment ρ a c).twist
      ((((centeredSegment ρ a c).length : ℝ) - 1) / 2)).base = ρ.twist c := by
  have : (((centeredSegment ρ a c).length : ℝ) - 1) / 2 = halfSpan a := rfl
  rw [this, twist_centeredSegment, centeredSegment_base]
  congr 1
  ring

end CenteredSegment

section Multisegments

variable (ρ : CuspidalDatum.{uV, uF} T) (a b : ℕ+)

/-- The multisegment `m_GL = [-α+β, α+β]_ρ + [-α+β-1, α+β-1]_ρ + ⋯ + [-α-β, α-β]_ρ` of
`b` segments of length `a`, with centres `β, β - 1, …, -β`: the multisegment of the
standard module `Δ([-α,α]_ρ)|·|^β × Δ([-α,α]_ρ)|·|^(β-1) × ⋯ × Δ([-α,α]_ρ)|·|^(-β)`
of the representation `π_GL` attached to `ρ ⊠ S_a ⊠ S_b`. -/
def glMultisegment : Multisegment.{uV, uF} T :=
  (Multiset.range b).map fun j : ℕ => centeredSegment ρ a (halfSpan b - j)

/-- The segments of `m_GL` with positive centre: `[-α+β, α+β]_ρ + ⋯ + [-α+κ, α+κ]_ρ`,
the centres `β, β - 1, …, κ`. -/
def upperHalf : Multisegment.{uV, uF} T :=
  (Multiset.range ((b : ℕ) / 2)).map fun j : ℕ => centeredSegment ρ a (halfSpan b - j)

/-- The segments of `m_GL` with negative centre: `[-α-κ, α-κ]_ρ + ⋯ + [-α-β, α-β]_ρ`,
the centres `-β, -(β - 1), …, -κ`. -/
def lowerHalf : Multisegment.{uV, uF} T :=
  (Multiset.range ((b : ℕ) / 2)).map fun j : ℕ => centeredSegment ρ a (-(halfSpan b - j))

/-- The multisegment
`m = m₀ + 2[-α+β, α+β]_ρ + 2[-α+β-1, α+β-1]_ρ + ⋯ + 2[-α+κ, α+κ]_ρ` of
Definition 6.4.1 of arXiv:2410.13504v3. -/
def multisegment (m₀ : Multisegment.{uV, uF} T) : Multisegment.{uV, uF} T :=
  m₀ + 2 • upperHalf ρ a b

theorem multisegment_def (m₀ : Multisegment.{uV, uF} T) :
    multisegment ρ a b m₀ = m₀ + upperHalf ρ a b + upperHalf ρ a b := by
  rw [multisegment, two_nsmul, add_assoc]

/-- The segments added to `m₀` are `[c - α, c + α]_ρ` for the centres `c` with
`κ ≤ c ≤ β` and `β - c ∈ ℤ`. -/
theorem mem_upperHalf_iff (Δ : Segment.{uV, uF} T) :
    Δ ∈ upperHalf ρ a b ↔
      ∃ c : ℝ, Δ = centeredSegment ρ a c ∧ kappa b ≤ c ∧ c ≤ halfSpan b ∧
        ∃ k : ℤ, halfSpan b - c = k := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp h
    rw [Multiset.mem_range] at hj
    refine ⟨halfSpan b - j, rfl, (kappa_le_halfSpan_sub_iff b j).mpr hj, ?_, j, ?_⟩
    · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    · push_cast
      ring
  · rintro ⟨c, rfl, hκ, hβ, k, hk⟩
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hc : c = halfSpan b - (k.toNat : ℕ) := by
      have : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
      rw [this]
      linarith
    refine Multiset.mem_map.mpr ⟨k.toNat, ?_, by rw [hc]⟩
    rw [Multiset.mem_range, ← kappa_le_halfSpan_sub_iff, ← hc]
    exact hκ

/-- Every segment added to `m₀` has positive centre (at least `κ`). -/
theorem upperHalf_centre_pos {Δ : Segment.{uV, uF} T} (h : Δ ∈ upperHalf ρ a b) :
    ∃ c : ℝ, 0 < c ∧ Δ = centeredSegment ρ a c := by
  obtain ⟨c, hΔ, hκ, -, -⟩ := (mem_upperHalf_iff ρ a b Δ).mp h
  exact ⟨c, lt_of_lt_of_le (kappa_pos b) hκ, hΔ⟩

@[simp]
theorem card_glMultisegment : Multiset.card (glMultisegment ρ a b) = b := by
  simp [glMultisegment]

@[simp]
theorem card_upperHalf : Multiset.card (upperHalf ρ a b) = (b : ℕ) / 2 := by
  simp [upperHalf]

@[simp]
theorem card_lowerHalf : Multiset.card (lowerHalf ρ a b) = (b : ℕ) / 2 := by
  simp [lowerHalf]

theorem upperHalf_le_glMultisegment : upperHalf ρ a b ≤ glMultisegment ρ a b :=
  Multiset.map_le_map (Multiset.range_le.mpr (Nat.div_le_self _ _))

private theorem degree_map_range (n : ℕ) (f : ℕ → ℝ) :
    Multisegment.degree ((Multiset.range n).map fun j => centeredSegment ρ a (f j)) =
      n * ((a : ℕ) * ρ.rank) := by
  simp [Multisegment.degree, Multiset.map_map, Function.comp_def, centeredSegment_degree]

/-- `m_GL` lives on `GL_(abd)`, `d = rank ρ`. -/
theorem degree_glMultisegment :
    (glMultisegment ρ a b).degree = (b : ℕ) * ((a : ℕ) * ρ.rank) :=
  degree_map_range ρ a _ _

theorem degree_upperHalf :
    (upperHalf ρ a b).degree = (b : ℕ) / 2 * ((a : ℕ) * ρ.rank) :=
  degree_map_range ρ a _ fun j : ℕ => halfSpan b - j

theorem degree_lowerHalf :
    (lowerHalf ρ a b).degree = (b : ℕ) / 2 * ((a : ℕ) * ρ.rank) :=
  degree_map_range ρ a _ fun j : ℕ => -(halfSpan b - j)

theorem degree_add (m m' : Multisegment.{uV, uF} T) :
    Multisegment.degree (m + m') = m.degree + m'.degree := by
  simp [Multisegment.degree, Multiset.map_add, Multiset.sum_add]

theorem degree_multisegment (m₀ : Multisegment.{uV, uF} T) :
    (multisegment ρ a b m₀).degree =
      m₀.degree + 2 * ((b : ℕ) / 2) * ((a : ℕ) * ρ.rank) := by
  rw [multisegment_def, degree_add, degree_add, degree_upperHalf]
  ring

private theorem map_range_eq_sum (n : ℕ) (f : ℕ → Segment.{uV, uF} T) :
    (Multiset.range n).map f = ∑ j ∈ Finset.range n, ({f j} : Multiset (Segment.{uV, uF} T)) := by
  rw [Finset.sum_eq_multiset_sum]
  have : (Finset.range n).val.map (fun j => ({f j} : Multiset (Segment.{uV, uF} T))) =
      ((Multiset.range n).map f).map (fun s => {s}) := by
    rw [Multiset.map_map]
    rfl
  rw [this, Multiset.sum_map_singleton]

/-- `m_GL` splits into its positive-centre half, its negative-centre half and, for odd
`b`, the segment `[-α, α]_ρ` of centre `0`. -/
theorem glMultisegment_eq :
    glMultisegment ρ a b = upperHalf ρ a b + lowerHalf ρ a b +
      (if Even (b : ℕ) then 0 else {centeredSegment ρ a 0}) := by
  simp only [glMultisegment, upperHalf, lowerHalf, map_range_eq_sum]
  rcases Nat.even_or_odd' (b : ℕ) with ⟨k, hk | hk⟩
  · have he : Even (b : ℕ) := ⟨k, by omega⟩
    have hd : (b : ℕ) / 2 = k := by omega
    have hβ : halfSpan b = k - 1 / 2 := by rw [halfSpan, hk]; push_cast; ring
    simp only [he, ↓reduceIte, add_zero]
    rw [hd, hk, two_mul, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 : j ≤ k - 1 := by omega
    have h2 : 1 ≤ k := by omega
    congr 2
    rw [hβ, Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  · have ho : ¬ Even (b : ℕ) := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    have hd : (b : ℕ) / 2 = k := by omega
    have hβ : halfSpan b = k := by rw [halfSpan, hk]; push_cast; ring
    simp only [ho, ↓reduceIte]
    rw [hd, hk, show 2 * k + 1 = k + (k + 1) by ring, Finset.sum_range_add,
      Finset.sum_range_succ', add_assoc]
    congr 1
    congr 1
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : j ≤ k - 1 := by omega
      have h2 : 1 ≤ k := by omega
      congr 2
      rw [hβ, Nat.cast_add, Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2]
      push_cast
      ring
    · rw [hβ, add_zero, sub_self]

end Multisegments

end Langlands.Endoscopy.CoTempered.HighlyNonTempered
