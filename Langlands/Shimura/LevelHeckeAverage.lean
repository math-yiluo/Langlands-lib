import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Shimura.LevelHeckeIrreducible

/-!
# Compact averages of translates of fixed vectors

For a smooth representation `ρ` of `G` over a field of characteristic zero, a compact open
level `K` and a `K`-fixed vector `v`, the `K`-average of `ρ(g) v` is the double-coset
operator `[K g K]` applied to `v`, divided by the number of cosets `K / (K ∩ g K g⁻¹)`.
-/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Langlands.Compact.CharZero

universe t v w

variable {k : Type t} [Field k] [CharZero k]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type w} [AddCommGroup V] [Module k V]

/-- **Averages of translates.** For `v` fixed by a compact open level `K`, the `K`-average of
`ρ(g) v` is `|K / (K ∩ g K g⁻¹)|⁻¹ • [K g K] v`. -/
theorem averageMap_apply_eq_heckeOperator (ρ : Representation k G V) (hρ : IsSmooth ρ)
    (K : CompactOpenLevel G) (g : G) (v : fixedVectors ρ K.subgroup) :
    averageMap ρ hρ K.openSubgroup K.isCompact (ρ g v) =
      (Fintype.card (HeckeCosets K K g) : k)⁻¹ • (heckeOperator ρ K K g v : V) := by
  have h := inv_card_smul_doubleCoset_apply K ρ hρ g v
  rw [smul_assoc, doubleCoset_smul] at h
  exact congrArg (fun w : fixedVectors ρ K.subgroup => (w : V)) h.symm

/-- The average of a translate of a fixed vector through the Hecke algebra: it is the action
of `|K / (K ∩ g K g⁻¹)|⁻¹ [K g K]`. -/
theorem averageMap_apply_eq_doubleCoset_smul (ρ : Representation k G V) (hρ : IsSmooth ρ)
    (K : CompactOpenLevel G) (g : G) (v : fixedVectors ρ K.subgroup) :
    averageMap ρ hρ K.openSubgroup K.isCompact (ρ g v) =
      (Fintype.card (HeckeCosets K K g) : k)⁻¹ •
        (((doubleCoset K g : LevelHeckeAlgebra k K.subgroup) • v : fixedVectors ρ K.subgroup) :
          V) := by
  rw [averageMap_apply_eq_heckeOperator, doubleCoset_smul]

end Langlands.Shimura.LevelHecke
