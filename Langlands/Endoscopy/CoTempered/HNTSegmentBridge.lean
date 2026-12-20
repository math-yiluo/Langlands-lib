import Langlands.Endoscopy.CoTempered.HNTSegments
import Langlands.Endoscopy.CoTempered.HighlyNonTempered

/-!
# Half-integral segments as Zelevinsky segments

`HalfSegment Λ` records a segment `[x, y]_ρ` by an abstract class `ρ : Λ`, the doubled
midpoint `x + y` and the length `y - x + 1`; the Library's `Segment T` records it by its
actual supercuspidal beginning `ρ|·|^x` and its length. A map `f : Λ → CuspidalDatum T`
sends the first encoding to the second. Under it the multisegments `HalfMultisegment.gl`
and `HalfMultisegment.hnt` of AGIKMS §6.4 become `HighlyNonTempered.glMultisegment` and
`HighlyNonTempered.multisegment`.
-/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open PadicField.TopologicalData HighlyNonTempered

universe uV uF l

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {Λ : Type l}

namespace HalfSegment

/-- The segment `[x, y]_{f ρ}` of a half-integral segment `[x, y]_ρ`: centre `(x + y)/2`,
length `y - x + 1`, beginning `(f ρ)|·|^x`. -/
def toSegment (f : Λ → CuspidalDatum.{uV, uF} T) (s : HalfSegment Λ) : Segment.{uV, uF} T :=
  centeredSegment (f s.ρ) s.len ((s.mid : ℝ) / 2)

variable (f : Λ → CuspidalDatum.{uV, uF} T)

@[simp]
theorem toSegment_length (s : HalfSegment Λ) : (s.toSegment f).length = s.len := rfl

@[simp]
theorem toSegment_rank (s : HalfSegment Λ) : (s.toSegment f).rank = (f s.ρ).rank := rfl

/-- The beginning of `[x, y]_{f ρ}` is `(f ρ)|·|^x` with `x = (mid - len + 1)/2`. -/
theorem toSegment_base (s : HalfSegment Λ) :
    (s.toSegment f).base = (f s.ρ).twist (((s.mid : ℝ) - ((s.len : ℕ) : ℝ) + 1) / 2) := by
  rw [toSegment, centeredSegment_base, halfSpan]
  congr 1
  ring

/-- The segment `[-α + c, α + c]_ρ`, `c = β - j`, of `HalfSegment.translate` goes to
`centeredSegment (f ρ) a (β - j)`. -/
theorem toSegment_translate (ρ : Λ) (a b : ℕ+) (j : ℕ) :
    (translate ρ a b j).toSegment f = centeredSegment (f ρ) a (halfSpan b - j) := by
  simp only [toSegment, translate, halfSpan]
  congr 1
  push_cast
  ring

/-- The segment `[-α, α]_ρ` goes to `centeredSegment (f ρ) a 0`. -/
theorem toSegment_central (ρ : Λ) (a : ℕ+) :
    (central ρ a).toSegment f = centeredSegment (f ρ) a 0 := by
  simp [toSegment, central]

/-- Twice `kappa`. -/
theorem kappaTwice_eq (b : ℕ+) : (kappaTwice b : ℝ) = 2 * kappa b := by
  unfold kappaTwice kappa
  split_ifs <;> norm_num

/-- The bound of `lt_half_iff_kappa_le` in terms of the centre `β - j` of `translate`. -/
theorem kappa_le_iff_kappaTwice_le (ρ : Λ) (a b : ℕ+) (j : ℕ) :
    kappa b ≤ halfSpan b - j ↔ (kappaTwice b : ℤ) ≤ (translate ρ a b j).mid := by
  rw [kappa_le_halfSpan_sub_iff, lt_half_iff_kappa_le]

end HalfSegment

namespace HalfMultisegment

/-- The multisegment of Library segments of a multisegment of half-integral segments. -/
def toMultisegment (f : Λ → CuspidalDatum.{uV, uF} T) (m : HalfMultisegment Λ) :
    Multisegment.{uV, uF} T :=
  m.map (HalfSegment.toSegment f)

variable (f : Λ → CuspidalDatum.{uV, uF} T)

theorem toMultisegment_add (m m' : HalfMultisegment Λ) :
    toMultisegment f (m + m') = toMultisegment f m + toMultisegment f m' :=
  Multiset.map_add _ _ _

/-- `m_GL` in the two encodings. -/
theorem toMultisegment_gl (ρ : Λ) (a b : ℕ+) :
    toMultisegment f (gl ρ a b) = glMultisegment (f ρ) a b := by
  simp only [toMultisegment, gl, glMultisegment, Multiset.map_map, Function.comp_def,
    HalfSegment.toSegment_translate]

/-- The doubled translates `2[-α+β, α+β]_ρ + ⋯ + 2[-α+κ, α+κ]_ρ` in the two encodings. -/
theorem toMultisegment_doubled (ρ : Λ) (a b : ℕ+) :
    toMultisegment f (doubled ρ a b) = 2 • upperHalf (f ρ) a b := by
  simp only [toMultisegment, doubled, upperHalf, Multiset.map_nsmul, Multiset.map_map,
    Function.comp_def, HalfSegment.toSegment_translate]

/-- The multisegment `m = m₀ + 2[-α+β, α+β]_ρ + ⋯ + 2[-α+κ, α+κ]_ρ` of AGIKMS
Definition 6.4.1 in the two encodings. -/
theorem toMultisegment_hnt (m₀ : HalfMultisegment Λ) (ρ : Λ) (a b : ℕ+) :
    toMultisegment f (hnt m₀ ρ a b) = multisegment (f ρ) a b (toMultisegment f m₀) := by
  rw [hnt, toMultisegment_add, toMultisegment_doubled, multisegment]

end HalfMultisegment

end Langlands.Endoscopy.CoTempered
