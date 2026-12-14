import Langlands.Representation.RealReductive.ZuckermanEuler
import Langlands.Representation.RealReductive.ZuckermanKoszulLevels
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Vanishing criteria for relative cohomology from Koszul rank estimates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Module KoszulIndex
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (t : LieSubalgebra ℂ L)

/-- The relative Chevalley–Eilenberg differential between cochain spaces. -/
def cochainDifferential (n : ℕ) : relativeCochains π t n →ₗ[ℂ] relativeCochains π t (n + 1) :=
  (Submodule.inclusion (show relativeCocycles π t (n + 1) ≤ relativeCochains π t (n + 1)
    from inf_le_left)).comp (relativeDifferential π t n)

@[simp] theorem cochainDifferential_apply (n : ℕ) (f : relativeCochains π t n)
    (x : Fin (n + 1) → L) :
    (cochainDifferential π t n f).val x = chevalleyEilenbergDifferential π n f.val x :=
  relativeDifferential_apply π t n f x

theorem rank_cochainDifferential (n : ℕ) :
    finrank ℂ (LinearMap.range (cochainDifferential π t n)) =
      finrank ℂ (relativeCoboundaries π t (n + 1)) := by
  unfold cochainDifferential
  rw [LinearMap.range_comp, range_relativeDifferential]
  exact (Submodule.equivMapOfInjective _ (Submodule.inclusion_injective _) _).finrank_eq.symm

theorem rank_cochainDifferential_dual (n : ℕ)
    [FiniteDimensional ℂ (relativeCochains π t n)]
    [FiniteDimensional ℂ (relativeCochains π t (n + 1))] :
    finrank ℂ (LinearMap.range (cochainDifferential π t n).dualMap) =
      finrank ℂ (relativeCoboundaries π t (n + 1)) := by
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, rank_cochainDifferential]

theorem subsingleton_of_rank_bound (n : ℕ) [FiniteDimensional ℂ (relativeCochains π t n)]
    (h : finrank ℂ (relativeCochains π t n) ≤
      finrank ℂ (relativeCoboundaries π t n) + finrank ℂ (relativeCoboundaries π t (n + 1))) :
    Subsingleton (relativeLieAlgebraCohomology π t n) := by
  have hle : relativeCocycles π t n ≤ relativeCochains π t n := inf_le_left
  let : FiniteDimensional ℂ (relativeCocycles π t n) := Submodule.finiteDimensional_of_le hle
  apply (Module.finrank_zero_iff (R := ℂ)).mp
  have := finrank_relativeCochains π t n
  omega

variable {I K J T : Type*} [LinearOrder T] [Fintype T]
  (s : T ↪ I) (p : T ↪ K) (P : KoszulIndex I K J → Prop)
  (hfin : ∀ i, FiniteDimensional ℂ (relativeCochains π t i))

include hfin in
/-- Vanishing in degrees below the number of matched directions. -/
theorem subsingleton_of_koszul_bounds (n : ℕ) [Finite (Level P n)]
    (hn : n < Fintype.card T)
    (hd : finrank ℂ (relativeCochains π t n) = Nat.card (Level P n))
    (hb : ∀ i, Bounds s p P i (finrank ℂ (LinearMap.range (cochainDifferential π t i)))) :
    Subsingleton (relativeLieAlgebraCohomology π t n) := by
  let := hfin n
  simp only [rank_cochainDifferential] at hb
  apply subsingleton_of_rank_bound
  rw [hd]
  refine card_level_le s p P hn ?_ (hb n)
  exact fun m hm => hm.symm ▸ hb m

include hfin in
/-- Reverse exterior degrees to apply the rank criterion to the transpose.
Here `n` is the cohomology degree and `r` is its complement in `N`. -/
theorem subsingleton_of_dual_koszul_bounds (N n r : ℕ) [Finite (Level P r)]
    (hn : n ≠ 0) (he : n + r = N) (hr : r < Fintype.card T)
    (hd : finrank ℂ (relativeCochains π t n) = Nat.card (Level P r))
    (hb : ∀ i j, i + 1 + j = N → Bounds s p P j
      (finrank ℂ (LinearMap.range (cochainDifferential π t i).dualMap))) :
    Subsingleton (relativeLieAlgebraCohomology π t n) := by
  let (i : ℕ) := hfin i
  have hb' (i j : ℕ) (h : i + 1 + j = N) :
      Bounds s p P j (finrank ℂ (relativeCoboundaries π t (i + 1))) := by
    rw [← rank_cochainDifferential_dual]
    exact hb i j h
  apply subsingleton_of_rank_bound
  rw [hd, add_comm]
  apply card_level_le s p P hr
  · intro j hj
    exact hb' n j (by omega)
  · have h := hb' (n - 1) r (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h

end Langlands.RealReductive.Zuckerman
