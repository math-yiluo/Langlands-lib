import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.Shimura.LevelHeckeAverage

/-! # Ordinary character distributions and raw level traces -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.LevelHecke

open BaseChange Hecke.TestFunction MeasureTheory

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The cosets for the raw operator and those for the integrated indicator are
indexed by the same quotient of the level. -/
def heckeCosetsEquivConjIntersection (K : CompactOpenLevel G) (g : G) :
    HeckeCosets K K g ≃ K.openSubgroup ⧸ conjIntersectionSubgroup K.openSubgroup g := by
  apply Subgroup.quotientEquivOfEq
  ext x
  rw [Subgroup.mem_subgroupOf, mem_heckeLevel, and_iff_right x.property]
  rfl

/-- Compact compression divides the raw double-coset operator by its degree. -/
theorem compressedAction_eq_smul_heckeOperator (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : CompactOpenLevel G) (g : G) :
    Jacquet.compressedAction ρ hρ K.openSubgroup K.isCompact g =
      (Fintype.card (HeckeCosets K K g) : ℂ)⁻¹ • heckeOperator ρ K K g := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact averageMap_apply_eq_heckeOperator ρ hρ K g v

/-- The ordinary character of the indicator is the mass of the level times
its raw double-coset trace. -/
theorem distribution_doubleCosetIndicator_eq_trace_heckeOperator
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (K : CompactOpenLevel G) (g : G) :
    Character.distribution μ ρ hρ (doubleCosetIndicator K.openSubgroup K.isCompact g) =
      (μ.real (K.openSubgroup : Set G) : ℂ) * LinearMap.trace ℂ _ (heckeOperator ρ K K g) := by
  let e := heckeCosetsEquivConjIntersection K g
  let := Fintype.ofEquiv _ e
  have hc : (Fintype.card (HeckeCosets K K g) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := twistedDistribution_doubleCosetIndicator μ ρ hρ K.openSubgroup K.isCompact g
    1 (fun _ hw => hw)
  rw [twistedDistribution_one] at h
  change _ = _ * LinearMap.trace ℂ _ (Jacquet.compressedAction ρ hρ.1 K.openSubgroup K.isCompact g) at h
  rw [h, ← Fintype.card_congr e, compressedAction_eq_smul_heckeOperator, map_smul,
    smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hc]
  rfl

/-- On the trivial line the trace is the full number of left cosets. -/
theorem trace_heckeOperator_trivial (K : CompactOpenLevel G) (g : G) :
    LinearMap.trace ℂ _ (heckeOperator (Representation.trivial ℂ G ℂ) K K g) =
      (Fintype.card (HeckeCosets K K g) : ℂ) := by
  have h : heckeOperator (Representation.trivial ℂ G ℂ) K K g =
      (Fintype.card (HeckeCosets K K g) : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [heckeOperator_apply_out]
    simp [Representation.trivial_apply, Nat.cast_smul_eq_nsmul]
  have ht : fixedVectors (Representation.trivial ℂ G ℂ) K.subgroup = ⊤ :=
    top_unique (fun _ _ _ => rfl)
  rw [h, map_smul, LinearMap.trace_id, ht, finrank_top, Module.finrank_self]
  simp

end Langlands.Shimura.LevelHecke
