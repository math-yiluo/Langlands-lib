import Langlands.Endoscopy.Weighted.DiagonalCompletion
import Langlands.Endoscopy.Weighted.DiagonalDeckComparison
import Mathlib.RingTheory.LaurentSeries

/-! # Laurent expansions of the diagonal function fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

section Coefficients
variable {k K : Type*} [Field k] [Field K] (f : k →+* K)

/-- Change coefficients in Laurent series by extending the map on the power series ring. -/
def laurentMap : LaurentSeries k →+* LaurentSeries K := by
  refine IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map f)) ?_
  intro x y h
  apply PowerSeries.map_injective f f.injective
  exact HahnSeries.ofPowerSeries_injective h

theorem laurentMap_apply (x : PowerSeries k) :
    laurentMap f (algebraMap (PowerSeries k) (LaurentSeries k) x) =
      algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.map f x) :=
  IsFractionRing.lift_algebraMap _ x

end Coefficients

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

namespace FibrePoint
variable {P s} (o : P.FibrePoint s) (E : Type*) [Field E]
    [Algebra (P.rationalPatch s) E] [IsFractionRing (P.rationalPatch s) E]

/-- Expansion of a rational function in the parameter at a branch of the cover. -/
def laurent : E →+* LaurentSeries K :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ K).comp o.series.toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp o.series_injective)

theorem laurent_apply (x : P.rationalPatch s) :
    o.laurent E (algebraMap (P.rationalPatch s) E x) =
      algebraMap (PowerSeries K) (LaurentSeries K) (o.series x) :=
  IsFractionRing.lift_algebraMap _ x

end FibrePoint

variable (F : Type*) [Field F] [Algebra (P.deckFixed s) F] [IsFractionRing (P.deckFixed s) F]

/-- Expansion of a rational function on the quotient at the marked point. -/
def markedLaurent : F →+* LaurentSeries k :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ k).comp (P.markedSeries s).toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp (P.markedSeries_injective s))

theorem markedLaurent_apply (x : P.deckFixed s) :
    P.markedLaurent s F (algebraMap (P.deckFixed s) F x) =
      algebraMap (PowerSeries k) (LaurentSeries k) (P.markedSeries s x) :=
  IsFractionRing.lift_algebraMap _ x

theorem arithmetic_series (x : P.rationalPatch s) :
    PowerSeries.map (arithmetic k K).toRingHom ((P.markedPoint s).series x) =
      (P.markedPoint s).series (P.rationalDeck s (P.multiplier s) x) := by
  ext j
  rw [PowerSeries.coeff_map]
  exact P.frobenius_atOrder s j x

variable (E : Type*) [Field E] [Algebra F E] [Algebra (P.rationalPatch s) E]
    [IsFractionRing (P.rationalPatch s) E] [IsScalarTower (P.deckFixed s) F E]

theorem map_markedLaurent (x : F) :
    laurentMap (algebraMap k K) (P.markedLaurent s F x) =
      (P.markedPoint s).laurent E (algebraMap F E x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := P.deckFixed s) x
  rw [map_div₀, map_div₀, map_div₀, map_div₀, P.markedLaurent_apply, P.markedLaurent_apply,
    laurentMap_apply, laurentMap_apply, P.map_markedSeries, P.map_markedSeries,
    P.map_baseChart, P.map_baseChart, FibrePoint.laurent_apply, FibrePoint.laurent_apply]

theorem arithmetic_laurent (x : E) :
    laurentMap (arithmetic k K).toRingHom ((P.markedPoint s).laurent E x) =
      (P.markedPoint s).laurent E (P.deckEquiv s F E (P.multiplier s) x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := P.rationalPatch s) x
  rw [map_div₀, map_div₀, map_div₀, map_div₀, P.deckEquiv_apply, P.deckEquiv_apply,
    FibrePoint.laurent_apply, FibrePoint.laurent_apply, laurentMap_apply, laurentMap_apply,
    P.arithmetic_series, P.arithmetic_series, FibrePoint.laurent_apply, FibrePoint.laurent_apply]

end Langlands.Endoscopy.Weighted.DiagonalPencil
