import Langlands.GroupScheme.Loop.LatticeBounds
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Submodule

/-! # Clearing denominators for GL lattices -/

noncomputable section

universe u

namespace Langlands.GroupScheme.Loop

namespace Lattice

variable {r : ℕ} {A : Type u} [CommRing A]

lemma raise_power {n m : ℕ} (h : n ≤ m) {L : DiscSubmodule r A} {x : Columns r A}
    (hx : (PowerSeries.X ^ n : PowerSeries A) • x ∈ L) :
    (PowerSeries.X ^ m : PowerSeries A) • x ∈ L := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul]
  exact L.smul_mem _ hx

lemma HasBounds.mono {n m : ℕ} {L : DiscSubmodule r A} (hL : HasBounds n L) (h : n ≤ m) :
    HasBounds m L :=
  ⟨fun x hx => raise_power h (hL.1 x hx), fun x hx => raise_power h (hL.2 x hx)⟩

lemma exists_pow_smul_mem_standard (x : Columns r A) :
    ∃ n : ℕ, (PowerSeries.X ^ n : PowerSeries A) • x ∈ standard r A := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (PowerSeries.X : PowerSeries A)) x
  obtain ⟨n, hn⟩ := s.property
  change PowerSeries.X ^ n = s.val at hn
  refine ⟨n, ?_⟩
  rw [hn]
  change ∀ i, ∃ a, algebraMap (PowerSeries A) (LaurentSeries A) a = s.val • x i at hs
  choose y hy using hs
  exact ⟨y, funext hy⟩

lemma exists_pow_smul_mem {L : DiscSubmodule r A}
    (h : Submodule.span (LaurentSeries A) (L : Set (Columns r A)) = ⊤) (x : Columns r A) :
    ∃ n : ℕ, (PowerSeries.X ^ n : PowerSeries A) • x ∈ L := by
  have hx : x ∈ Submodule.span (LaurentSeries A) (L : Set (Columns r A)) := by simp [h]
  rw [IsLocalization.mem_span_iff (Submonoid.powers (PowerSeries.X : PowerSeries A)),
    Submodule.span_eq] at hx
  obtain ⟨y, hy, s, rfl⟩ := hx
  obtain ⟨n, hn⟩ := s.property
  change PowerSeries.X ^ n = s.val at hn
  refine ⟨n, ?_⟩
  rw [hn, ← smul_assoc, IsLocalization.smul_mk'_self, map_one, one_smul]
  exact hy

lemma uniform_power {U V : DiscSubmodule r A} (hu : U.FG)
    (hv : ∀ x : Columns r A, ∃ n : ℕ, (PowerSeries.X ^ n : PowerSeries A) • x ∈ V) :
    ∃ n : ℕ, ∀ x ∈ U, (PowerSeries.X ^ n : PowerSeries A) • x ∈ V := by
  obtain ⟨s, rfl⟩ := hu
  choose f hf using hv
  refine ⟨s.sup f, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact raise_power (Finset.le_sup (f := f) hy) (hf y)
  | zero => simp
  | add _ _ _ _ hx hy => rw [smul_add]; exact V.add_mem hx hy
  | smul a y _ hy => rw [smul_comm]; exact V.smul_mem a hy

end Lattice

open Langlands.GroupScheme.Loop.Lattice

/-- Finite generation and full span give symmetric bounds, monotone in the exponent. -/
theorem latticeBounds : LatticeBoundsStatement.{u} := by
  intro r A _ L
  obtain ⟨m, hm⟩ := uniform_power (Submodule.fg_range (includeDisc r A))
    (exists_pow_smul_mem L.property.full)
  obtain ⟨n, hn⟩ := uniform_power (Module.Finite.iff_fg.mp L.property.finite)
    exists_pow_smul_mem_standard
  exact ⟨⟨max m n, fun x hx => raise_power (le_max_left _ _) (hm x hx),
    fun x hx => raise_power (le_max_right _ _) (hn x hx)⟩, fun h hb => HasBounds.mono hb h⟩

end Langlands.GroupScheme.Loop
