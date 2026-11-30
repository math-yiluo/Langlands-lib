import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.KTheory.LocalRootsOfUnityStatement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Finiteness of the roots of unity of a nonarchimedean local field

This file proves `LocalRootsOfUnityStatement` as `localRootsOfUnity`.

For the ultrametric norm `LocalGalois.localNormedField`, a small ball about
one contains no torsion unit other than one. Compactness of the closed unit
ball then bounds the number of torsion units (`finite_localTorsionUnits`),
and Lagrange's theorem with the cyclicity of finite subgroups of the units
of a field gives the three conjuncts.
-/

noncomputable section

namespace Langlands.KTheory

open ValuativeRel

universe u

section SmallBall

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

private theorem norm_pow_sub_one_le {x : F} (hx : ‖x‖ = 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have decompose : x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) := by
      rw [pow_succ']
      ring
    rw [decompose]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    simpa only [norm_mul, hx, one_mul] using ih

private theorem norm_geom_sum_sub_cast_le {x : F} (hx : ‖x‖ = 1) (k : ℕ) :
    ‖(∑ i ∈ Finset.range k, x ^ i) - (k : F)‖ ≤ ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ', Nat.cast_succ,
      show x ^ k + (∑ i ∈ Finset.range k, x ^ i) - ((k : F) + 1) =
          (x ^ k - 1) + ((∑ i ∈ Finset.range k, x ^ i) - (k : F)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_pow_sub_one_le hx k) ih)

omit [IsUltrametricDist F] in
private theorem norm_eq_one_of_torsion_unit {x : Fˣ} (hx : IsOfFinOrder x) :
    ‖(x : F)‖ = 1 := by
  have hpow : (x : F) ^ orderOf x = 1 :=
    congrArg (fun y : Fˣ => (y : F)) (pow_orderOf_eq_one x)
  have : ‖(x : F)‖ ^ orderOf x = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hx.orderOf_pos.ne').mp this

private theorem unit_eq_one_of_prime_order_in_ball {r : ℝ}
    (hr : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : F) ≠ 0 → r ≤ ‖(ℓ : F)‖)
    {x : Fˣ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hpow : x ^ ℓ = 1) (hx : ‖(x : F) - 1‖ < r) :
    x = 1 := by
  apply Units.ext
  change (x : F) = 1
  have hpowF : (x : F) ^ ℓ = 1 := congrArg (fun y : Fˣ => (y : F)) hpow
  by_cases hzero : (ℓ : F) = 0
  · let : Fact ℓ.Prime := ⟨hℓ⟩
    let : CharP F ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hzero
    have hnil : ((x : F) - 1) ^ ℓ = 0 := by rw [sub_pow_char, hpowF, one_pow, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hℓ.ne_zero).mp hnil)
  · by_contra hne
    have hprod := geom_sum_mul (x : F) ℓ
    rw [hpowF, sub_self] at hprod
    have hsum := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
    have htorsion := isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ, hℓ.pos, hpow⟩
    have hbound := norm_geom_sum_sub_cast_le (norm_eq_one_of_torsion_unit htorsion) ℓ
    rw [hsum, zero_sub, norm_neg] at hbound
    exact (not_lt_of_ge ((hr ℓ hℓ hzero).trans hbound)) hx

private theorem unit_eq_one_of_torsion_in_ball {r : ℝ}
    (hr : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : F) ≠ 0 → r ≤ ‖(ℓ : F)‖)
    {x : Fˣ} (htorsion : IsOfFinOrder x) (hx : ‖(x : F) - 1‖ < r) : x = 1 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  let k := orderOf x / ℓ
  have hk : orderOf (x ^ k) = ℓ := orderOf_pow_orderOf_div htorsion.orderOf_pos.ne' hdvd
  have hpow : (x ^ k) ^ ℓ = 1 := hk ▸ pow_orderOf_eq_one (x ^ k)
  have hsmall : ‖((x ^ k : Fˣ) : F) - 1‖ < r :=
    (norm_pow_sub_one_le (norm_eq_one_of_torsion_unit htorsion) k).trans_lt hx
  have heq := unit_eq_one_of_prime_order_in_ball hr hℓ hpow hsmall
  exact hℓ.ne_one (hk.symm.trans (orderOf_eq_one_iff.mpr heq))

end SmallBall

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

private theorem prime_cast_norm_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ringChar 𝓀[F] ≠ ℓ) : ‖(ℓ : F)‖ = 1 := by
  let A := (valuation F).valuationSubring
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one F ℓ)
  rw [← norm_one (α := F)]
  apply (LocalGalois.localNormedField_le F 1 (ℓ : F)).mpr
  rw [map_one]
  exact le_of_not_gt fun hlt => by
    have hmem : (ℓ : A) ∈ IsLocalRing.maximalIdeal A := by
      apply ((valuation F).mem_maximalIdeal_iff).mpr
      change valuation F (A.subtype (ℓ : A)) < 1
      simpa only [map_natCast] using hlt
    have hzero := (IsLocalRing.residue_eq_zero_iff (ℓ : A)).mpr hmem
    rw [map_natCast] at hzero
    exact CharP.cast_ne_zero_of_ne_of_prime 𝓀[F] hℓ hne hzero

private theorem exists_prime_cast_norm_lower_bound :
    ∃ r : ℝ, 0 < r ∧ ∀ ℓ : ℕ, ℓ.Prime → (ℓ : F) ≠ 0 → r ≤ ‖(ℓ : F)‖ := by
  let p := ringChar 𝓀[F]
  by_cases hp : (p : F) = 0
  · refine ⟨1, zero_lt_one, fun ℓ hℓ hzero => ?_⟩
    have hne : p ≠ ℓ := fun h => hzero (h ▸ hp)
    rw [prime_cast_norm_eq_one F hℓ hne]
  · refine ⟨‖(p : F)‖, norm_pos_iff.mpr hp, fun ℓ hℓ _ => ?_⟩
    by_cases heq : p = ℓ
    · rw [heq]
    · rw [prime_cast_norm_eq_one F hℓ heq]
      exact IsUltrametricDist.norm_natCast_le_one F p

/-- The subgroup of all torsion units of a nonarchimedean local field is finite. -/
theorem finite_localTorsionUnits : Finite (CommGroup.torsion Fˣ) := by
  classical
  let T := CommGroup.torsion Fˣ
  obtain ⟨r, hr, hbound⟩ := exists_prime_cast_norm_lower_bound F
  have hcompact : IsCompact (Metric.closedBall (0 : F) 1) := by
    convert IsNonarchimedeanLocalField.isCompact_closedBall F 1 using 1
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    simpa only [norm_one, map_one] using LocalGalois.localNormedField_le F x 1
  obtain ⟨centers, hfin, hcover⟩ := Metric.totallyBounded_iff.mp
    hcompact.totallyBounded (r / 2) (half_pos hr)
  have nearCenter (x : T) : ∃ c : centers, dist ((x.1 : Fˣ) : F) c.1 < r / 2 := by
    have hmem : ((x.1 : Fˣ) : F) ∈ Metric.closedBall (0 : F) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_eq_one_of_torsion_unit x.2]
    simpa only [Set.mem_iUnion, Metric.mem_ball, SetCoe.exists] using hcover hmem
  choose center hcenter using nearCenter
  let : Finite centers := hfin
  apply Finite.of_injective center
  intro x y hxy
  have hdist : dist ((x.1 : Fˣ) : F) ((y.1 : Fˣ) : F) < r := by
    refine (dist_triangle _ (center y).1 _).trans_lt ?_
    have hx := hcenter x
    have hy := hcenter y
    rw [hxy] at hx
    rw [dist_comm (center y).1]
    linarith
  have hsmall : ‖((((x / y : T) : Fˣ) : F)) - 1‖ < r := by
    change ‖(((x.1 / y.1 : Fˣ) : F)) - 1‖ < r
    rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div,
      norm_eq_one_of_torsion_unit y.2, div_one]
    rwa [dist_eq_norm] at hdist
  have heq := unit_eq_one_of_torsion_in_ball hbound (x / y).2 hsmall
  exact Subtype.ext (div_eq_one.mp heq)

end LocalField

/-- All roots of unity in a nonarchimedean local field form the full group
of roots of unity of their cardinality. -/
theorem localRootsOfUnity : LocalRootsOfUnityStatement.{u} := by
  intro F _ _ _ _
  dsimp only
  let T := CommGroup.torsion Fˣ
  let : Finite T := finite_localTorsionUnits F
  let n := Nat.card T
  have hn : 0 < n := Nat.card_pos
  let : NeZero n := ⟨hn.ne'⟩
  have hsubgroup : rootsOfUnity n F = T := by
    ext x
    rw [mem_rootsOfUnity]
    constructor
    · intro hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx⟩
    · intro hx
      exact congrArg (fun y : T => (y : Fˣ)) (pow_card_eq_one' (x := (⟨x, hx⟩ : T)))
  have hcard : Nat.card (rootsOfUnity n F) = n := by rw [hsubgroup]
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hcard
  exact ⟨hn, ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩, hsubgroup⟩

end Langlands.KTheory
