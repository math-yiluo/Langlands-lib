import Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteImageProof
import Langlands.LocalFactor.Ramification.FiniteTameInertiaProof
import Langlands.GaloisCohomology.Local.Arithmetic.Extension
import Mathlib.Algebra.CharP.Algebra

/-!
# Restrictions of wild inertia and of high upper ramification groups

Let `K` be a nonarchimedean local field with separable closure `Ω` and residue
characteristic `p`. At every finite Galois subextension `L` of `Ω/K`:

* the first lower ramification group of `L/K` is a `p`-group
  (`isPGroup_localLowerRamificationGroup_one`), so every element of wild inertia has
  `p`-power order after restriction to `L` (`exists_pow_eq_one_of_mem_localWildInertia`);
* some absolute upper ramification group `G^u` with `u > 0` restricts trivially to `L`
  (`exists_pos_forall_absoluteFiniteRestriction_eq_one`), and every `G^u` with `u > 0` is
  contained in wild inertia (`localAbsoluteUpperRamificationGroup_le_localWildInertia`).

These are Serre, *Local Fields*, IV §2, Corollary 3 (`G_1` is a `p`-group) and IV §3
(the upper filtration of a finite quotient is the image of the absolute one and is
eventually trivial).
-/

noncomputable section

namespace Langlands.Ramification.Local

open ValuativeRel

universe uK uΩ uL

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- For a finite extension `L/K` of a nonarchimedean local field, the first lower
ramification group of `L/K` is a `p`-group, `p` the residue characteristic of `K`. -/
theorem isPGroup_localLowerRamificationGroup_one (L : Type uL) [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    IsPGroup (ringChar 𝓀[K]) (lowerRamificationGroup (localTopologicalData K L) K 1) := by
  let T := localTopologicalData K L
  let := T.topology
  let := T.valuativeRel
  let := T.valuativeExtension
  let := T.localField
  let := integerAction T K
  have hpm : ((ringChar 𝓀[K] : ℕ) : T.Integers) ∈ IsLocalRing.maximalIdeal T.Integers := by
    rw [Algebra.ringChar_eq 𝓀[K] 𝓀[L], ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  obtain ⟨b, hb⟩ := exists_lowerRamificationGroup_eq_bot (K₀ := K) T K
  exact Ramification.isPGroup_lowerGroup_one_of_terminates hpm ⟨b, hb b le_rfl⟩

variable (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Every element of wild inertia restricts, at each finite Galois subextension `L`, to an
element of order a power of the residue characteristic. -/
theorem exists_pow_eq_one_of_mem_localWildInertia {σ : Ω ≃ₐ[K] Ω}
    (hσ : σ ∈ localWildInertia K Ω) (L : FiniteGaloisIntermediateField K Ω) :
    ∃ a : ℕ, absoluteFiniteRestriction K Ω L σ ^ ringChar 𝓀[K] ^ a = 1 := by
  have hwild := absoluteUpperWildInertia K Ω
  unfold AbsoluteUpperWildInertia at hwild
  rw [hwild] at hσ
  have hL : absoluteFiniteRestriction K Ω L σ ∈
      lowerRamificationGroup (localTopologicalData K L) K 1 :=
    Subgroup.mem_iInf.mp hσ L
  obtain ⟨a, ha⟩ := isPGroup_localLowerRamificationGroup_one K L ⟨_, hL⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- For each finite Galois subextension `L`, some absolute upper ramification group `G^u`
with `u > 0` restricts trivially to `L`. -/
theorem exists_pos_forall_absoluteFiniteRestriction_eq_one
    (L : FiniteGaloisIntermediateField K Ω) :
    ∃ u : ℝ, 0 < u ∧ ∀ σ ∈ localAbsoluteUpperRamificationGroup K Ω u,
      absoluteFiniteRestriction K Ω L σ = 1 := by
  obtain ⟨b, hb⟩ := exists_upperRamificationGroup_eq_bot (localTopologicalData K L) K
  have hb1 : (1 : ℝ) ≤ max b 1 := le_max_right b 1
  refine ⟨max b 1, one_pos.trans_le hb1, fun σ hσ => ?_⟩
  have himage := Wintenberger.localAbsoluteUpperFiniteImage K Ω L (max b 1) (by linarith)
  have hmem : absoluteFiniteRestriction K Ω L σ ∈ localUpperRamificationGroup K L (max b 1) := by
    rw [← himage]
    exact Subgroup.mem_map_of_mem _ hσ
  change absoluteFiniteRestriction K Ω L σ ∈
    upperRamificationGroup (localTopologicalData K L) K (max b 1) at hmem
  rw [hb _ (le_max_left b 1)] at hmem
  exact Subgroup.mem_bot.mp hmem

end Langlands.Ramification.Local
