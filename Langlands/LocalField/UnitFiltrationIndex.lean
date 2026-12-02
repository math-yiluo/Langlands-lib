import Langlands.LocalField.ResidueNormalization
import Mathlib.GroupTheory.Index

/-!
# Indices of the principal unit filtration of a local field

For a nonarchimedean local field `F` with residue field `𝓀[F]` of order `q`, and the unit
filtration `U^n = FML.unitFiltration F n`, this module proves `[U^n : U^(n+1)] = q` for
`n ≥ 1` and hence `[U^a : U^b] = q^(b-a)` for `1 ≤ a ≤ b`.
-/

noncomputable section

universe u

open scoped ValuativeRel

namespace Langlands.FML

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A positive layer of the unit filtration is the congruence condition alone: a field unit
congruent to one to order `n ≥ 1` is automatically an integral unit. -/
theorem mem_unitFiltration_iff_of_pos {n : ℕ} (hn : 0 < n) (u : Fˣ) :
    u ∈ unitFiltration F n ↔ ((n : ℤ) : WithTop ℤ) ≤ ord F ((u : F) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [mem_unitFiltration_succ, mem_lattice]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [mem_unitGroup_iff_ord_eq_zero]
  have hpos : ord F (1 : F) < ord F ((u : F) - 1) := by
    rw [ord_one]
    refine lt_of_lt_of_le ?_ h
    exact_mod_cast (by omega : (0 : ℤ) < ((m + 1 : ℕ) : ℤ))
  rw [(ord F).map_eq_of_lt_sub hpos, ord_one]

/-- The unit filtration decreases at positive levels. -/
theorem unitFiltration_succ_le {n : ℕ} (hn : 0 < n) :
    unitFiltration F (n + 1) ≤ unitFiltration F n := by
  intro u hu
  rw [mem_unitFiltration_iff_of_pos F hn]
  rw [mem_unitFiltration_iff_of_pos F (Nat.succ_pos n)] at hu
  refine le_trans ?_ hu
  exact_mod_cast (by omega : ((n : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ))

/-- The unit filtration is antitone on positive levels. -/
theorem unitFiltration_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    unitFiltration F b ≤ unitFiltration F a := by
  intro u hu
  rw [mem_unitFiltration_iff_of_pos F ha]
  rw [mem_unitFiltration_iff_of_pos F (lt_of_lt_of_le ha hab)] at hu
  refine le_trans ?_ hu
  exact_mod_cast (by omega : ((a : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ))

variable {F}

private theorem le_ord_div_iff {x t : F} {n : ℤ} (htn : ord F t = n) (k : ℤ) :
    (k : WithTop ℤ) ≤ ord F (x / t) ↔ ((k + n : ℤ) : WithTop ℤ) ≤ ord F x := by
  rw [div_eq_mul_inv, ord_mul, AddValuation.map_inv, htn]
  induction ord F x using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_le_coe,
      WithTop.coe_le_coe]
    omega

private theorem ord_uniformizer_pow (n : ℕ) :
    ord F (LocalField.uniformizer F ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [(ord F).map_pow, LocalField.ord_uniformizer]
  simp

private theorem mem_maximalIdeal_iff_one_le (x : 𝒪[F]) :
    x ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ ((1 : ℤ) : WithTop ℤ) ≤ ord F (x : F) := by
  rw [mem_maximalIdeal_iff_ord_pos F x]
  induction ord F (x : F) using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_le_coe]
    omega

private theorem levelCoord_mem {n : ℕ} (hn : 0 < n) (u : unitFiltration F n) :
    (((u : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n ∈ 𝒪[F] := by
  rw [← ord_nonneg_iff_mem_integer]
  have h := (le_ord_div_iff (x := ((u : Fˣ) : F) - 1) (ord_uniformizer_pow (F := F) n) 0).mpr
  rw [zero_add] at h
  exact_mod_cast h ((mem_unitFiltration_iff_of_pos F hn u).mp u.property)

/-- The integral coefficient `(u - 1)/ϖ^n` in the valuation ring. -/
private def levelCoord {n : ℕ} (hn : 0 < n) (u : unitFiltration F n) : 𝒪[F] :=
  ⟨(((u : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n, levelCoord_mem hn u⟩

/-- The homomorphism `U^n → 𝓀[F]`, `u ↦ (u - 1)/ϖ^n mod 𝔪`, for `n ≥ 1`. -/
private def levelMap {n : ℕ} (hn : 0 < n) : unitFiltration F n →* Multiplicative 𝓀[F] where
  toFun u := Multiplicative.ofAdd (IsLocalRing.residue 𝒪[F] (levelCoord hn u))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change IsLocalRing.residue 𝒪[F] (levelCoord hn 1) = 0
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_one_le]
    simp [levelCoord]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change IsLocalRing.residue 𝒪[F] (levelCoord hn (u * v)) =
      IsLocalRing.residue 𝒪[F] (levelCoord hn u) + IsLocalRing.residue 𝒪[F] (levelCoord hn v)
    rw [← map_add, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_one_le]
    have hϖ : LocalField.uniformizer F ^ n ≠ 0 :=
      pow_ne_zero _ (LocalField.uniformizer_ne_zero F)
    have he : ((levelCoord hn (u * v) - (levelCoord hn u + levelCoord hn v) : 𝒪[F]) : F) =
        ((((u : Fˣ) : F) - 1) * (((v : Fˣ) : F) - 1)) / LocalField.uniformizer F ^ n := by
      change ((((u * v : unitFiltration F n) : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n -
          ((((u : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n +
            (((v : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n) = _
      simp only [Subgroup.coe_mul, Units.val_mul]
      field_simp
      ring
    rw [he, le_ord_div_iff (ord_uniformizer_pow n), ord_mul]
    have hu := (mem_unitFiltration_iff_of_pos F hn u).mp u.property
    have hv := (mem_unitFiltration_iff_of_pos F hn v).mp v.property
    refine le_trans ?_ (add_le_add hu hv)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    omega

private theorem levelMap_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (levelMap (F := F) hn) := by
  intro c
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (Multiplicative.toAdd c)
  have hϖ : LocalField.uniformizer F ^ n ≠ 0 :=
    pow_ne_zero _ (LocalField.uniformizer_ne_zero F)
  have ha0 : 0 ≤ ord F (a : F) := (ord_nonneg_iff_mem_integer F (a : F)).mpr a.property
  have hord : ((n : ℤ) : WithTop ℤ) ≤ ord F ((a : F) * LocalField.uniformizer F ^ n) := by
    rw [ord_mul, ord_uniformizer_pow, add_comm]
    simpa using add_le_add_right ha0 ((n : ℤ) : WithTop ℤ)
  have hw : (1 : F) + (a : F) * LocalField.uniformizer F ^ n ≠ 0 := by
    intro h0
    have h1 : (a : F) * LocalField.uniformizer F ^ n = -1 := by
      linear_combination h0
    rw [h1, ord_neg, ord_one] at hord
    have : ((n : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := hord
    rw [WithTop.coe_le_coe] at this
    omega
  let w : Fˣ := Units.mk0 _ hw
  have hwmem : w ∈ unitFiltration F n := by
    rw [mem_unitFiltration_iff_of_pos F hn]
    simpa [w] using hord
  refine ⟨⟨w, hwmem⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change IsLocalRing.residue 𝒪[F] (levelCoord hn ⟨w, hwmem⟩) = Multiplicative.toAdd c
  rw [← ha]
  congr 1
  apply Subtype.ext
  simp only [levelCoord, w, Units.val_mk0]
  field_simp
  ring

private theorem levelMap_ker {n : ℕ} (hn : 0 < n) :
    (levelMap (F := F) hn).ker = (unitFiltration F (n + 1)).subgroupOf (unitFiltration F n) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_unitFiltration_iff_of_pos F (Nat.succ_pos n)]
  change Multiplicative.ofAdd (IsLocalRing.residue 𝒪[F] (levelCoord hn u)) = 1 ↔ _
  rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_one_le]
  change ((1 : ℤ) : WithTop ℤ) ≤ ord F ((((u : Fˣ) : F) - 1) / LocalField.uniformizer F ^ n) ↔ _
  rw [le_ord_div_iff (ord_uniformizer_pow n)]
  push_cast
  rw [add_comm]

variable (F)

/-- **`[U^n : U^(n+1)] = q`** for `n ≥ 1`: the map `u ↦ (u - 1)/ϖ^n mod 𝔪` identifies
`U^n/U^(n+1)` with the additive group of the residue field. -/
theorem relIndex_unitFiltration_succ {n : ℕ} (hn : 0 < n) :
    (unitFiltration F (n + 1)).relIndex (unitFiltration F n) = Nat.card 𝓀[F] := by
  rw [Subgroup.relIndex, Subgroup.index, ← levelMap_ker hn]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (levelMap_surjective hn)).toEquiv]
  rfl

/-- **`[U^a : U^b] = q^(b-a)`** for `1 ≤ a ≤ b`, where `q` is the order of the residue
field. -/
theorem relIndex_unitFiltration {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (unitFiltration F b).relIndex (unitFiltration F a) = Nat.card 𝓀[F] ^ (b - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp [Subgroup.relIndex_self]
  | succ k ih =>
    rw [← add_assoc, ← Subgroup.relIndex_mul_relIndex _ _ _
      (unitFiltration_succ_le F (by omega)) (unitFiltration_le_of_le F ha (by omega)),
      relIndex_unitFiltration_succ F (by omega), ih (by omega)]
    rw [show a + k + 1 - a = (a + k - a) + 1 by omega, pow_succ, mul_comm]

end Langlands.FML
