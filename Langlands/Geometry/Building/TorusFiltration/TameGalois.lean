import Langlands.Geometry.Building.TorusFiltration.TameDegree
import Langlands.Geometry.Building.TorusFiltration.GeometricPrincipalUnits
import Langlands.Geometry.Building.Kottwitz.CompositumUniformizer
import Langlands.Galois.Local.SeparableHenselian
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Principal roots and tame extensions of the maximal unramified field -/

noncomputable section

universe u

open IsLocalRing Polynomial
open Langlands.BruhatTits.IntegralModels Langlands.LocalField Langlands.LocalGalois
open Langlands.LocalGalois.Separable
open scoped NNReal ValuativeRel IntermediateField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Geometry.Building

/-! ### Principal roots in local rings -/

section Generic

variable {R : Type*} [CommRing R] [IsLocalRing R] {d : ℕ}

theorem isUnit_of_sub_one_mem_maximalIdeal {y : R} (hy : y - 1 ∈ maximalIdeal R) :
    IsUnit y := by
  by_contra h
  have h₁ : y ∈ maximalIdeal R := h
  have h₂ : (1 : R) ∈ maximalIdeal R := by
    simpa using sub_mem h₁ hy
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h₂)

/-- Two principal units with the same `d`-th power agree when `d` is a unit. -/
theorem eq_of_pow_eq_of_sub_one_mem (hd : IsUnit (d : R)) {y y' : R} (h : y ^ d = y' ^ d)
    (hy : y - 1 ∈ maximalIdeal R) (hy' : y' - 1 ∈ maximalIdeal R) : y = y' := by
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := X ^ d - C (y' ^ d)) ?_ ?_ ?_ ?_
  · simp [h]
  · simp
  · have hm : y - y' ∈ maximalIdeal R := by
      simpa using sub_mem hy hy'
    exact hm
  · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X]
    exact hd.mul ((isUnit_of_sub_one_mem_maximalIdeal hy).pow _)

end Generic

section Henselian

variable {R : Type*} [CommRing R] [HenselianLocalRing R] {d : ℕ}

/-- In a Henselian local ring, a principal unit has a principal `d`-th root when `d` is a
unit. -/
theorem exists_pow_eq_of_sub_one_mem (hd : IsUnit (d : R)) {z : R}
    (hz : z - 1 ∈ maximalIdeal R) : ∃ y : R, y ^ d = z ∧ y - 1 ∈ maximalIdeal R := by
  have hd₀ : d ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨y, hy, hy₁⟩ := HenselianLocalRing.is_henselian (X ^ d - C z)
    (monic_X_pow_sub_C z hd₀) 1 (by simpa using neg_mem hz) (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X, one_pow, mul_one]
      exact hd)
  refine ⟨y, ?_, hy₁⟩
  simpa [IsRoot, sub_eq_zero] using hy

end Henselian

section Generic

variable {R : Type*} [CommRing R] [IsLocalRing R] {d : ℕ}

/-- For a principal unit `y` and a unit `d`, `y ^ d - 1` is a unit multiple of `y - 1`. -/
theorem exists_isUnit_pow_sub_one (hd : IsUnit (d : R)) {y : R} (hy : y - 1 ∈ maximalIdeal R) :
    ∃ w : R, IsUnit w ∧ y ^ d - 1 = w * (y - 1) := by
  refine ⟨∑ i ∈ Finset.range d, y ^ i, ?_, (geom_sum_mul y d).symm⟩
  have hmem : ∑ i ∈ Finset.range d, y ^ i - (d : R) ∈ maximalIdeal R := by
    have hd' : (d : R) = ∑ _i ∈ Finset.range d, (1 : R) := by simp
    rw [hd', ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow y 1 i
    rw [one_pow] at hc
    rw [hc]
    exact Ideal.mul_mem_right _ _ hy
  by_contra h
  have h₁ : ∑ i ∈ Finset.range d, y ^ i ∈ maximalIdeal R := h
  have h₂ : (d : R) ∈ maximalIdeal R := by
    simpa using sub_mem h₁ hmem
  exact h₂ hd

end Generic

/-! ### Principal roots in the separable closure -/

section Separable

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "A" => sepClosureIntegers F
local notation "v" => sepClosureValuation F
local notation "ν" => algebraicExtensionAddValuation F Ω

private local instance sepIntegersHenselian : HenselianLocalRing A := sepClosed_henselian A

theorem value_eq_of_addValue_eq {x y : Ω} (h : ν x = ν y) : v x = v y := by
  have h₁ := (logAdditiveValuation_le_iff v (localLogScale F) (localLogScale_pos F) x y).mp
    (show ν x ≤ ν y from h.le)
  have h₂ := (logAdditiveValuation_le_iff v (localLogScale F) (localLogScale_pos F) y x).mp
    (show ν y ≤ ν x from h.ge)
  exact le_antisymm h₂ h₁

theorem addValue_eq_of_value_eq {x y : Ω} (h : v x = v y) : ν x = ν y := by
  change logAdditiveValuation v (localLogScale F) (localLogScale_pos F) x =
    logAdditiveValuation v (localLogScale F) (localLogScale_pos F) y
  exact le_antisymm
    ((logAdditiveValuation_le_iff v (localLogScale F) (localLogScale_pos F) x y).mpr h.ge)
    ((logAdditiveValuation_le_iff v (localLogScale F) (localLogScale_pos F) y x).mpr h.le)

theorem value_eq_one_of_sub_one_lt {z : Ω} (hz : v (z - 1) < 1) : v z = 1 := by
  calc
    v z = v (1 + (z - 1)) := congrArg v (by ring)
    _ = 1 := (v).map_one_add_of_lt hz

/-- A natural number prime to the residue characteristic is a unit in the separable
valuation ring. -/
theorem isUnit_natCast_sepClosureIntegers {d : ℕ} (hd : ¬ ringChar 𝓀[F] ∣ d) :
    IsUnit (d : A) := by
  let : Algebra 𝓀[F] (ResidueField O) := (residueToFixedField F).toAlgebra
  have h₁ : (d : ResidueField O) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueField O) (ringChar (ResidueField O)),
      ← Algebra.ringChar_eq 𝓀[F] (ResidueField O)]
    exact hd
  have h₂ : IsUnit (d : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact h₁
  simpa using h₂.map (fixedFieldIntegerInclusion F)

variable {F}

/-- A principal unit of `F^sep` has a principal `d`-th root of the same depth when `d` is a
unit. -/
theorem exists_principal_root {d : ℕ} (hd : IsUnit (d : A)) {z : Ω} (hz : v (z - 1) < 1) :
    ∃ y : Ω, y ^ d = z ∧ v (y - 1) = v (z - 1) := by
  let z' : A := ⟨z, (value_eq_one_of_sub_one_lt F hz).le⟩
  have hz' : z' - 1 ∈ maximalIdeal A := (mem_maximalIdeal_iff_lt v _).mpr hz
  obtain ⟨y, hy, hy₁⟩ := exists_pow_eq_of_sub_one_mem hd hz'
  obtain ⟨w, hw, hw'⟩ := exists_isUnit_pow_sub_one hd hy₁
  have hwv : v (w : Ω) = 1 := (isUnit_iff_eq_one v w).mp hw
  refine ⟨(y : Ω), congrArg Subtype.val hy, ?_⟩
  have h := congrArg (fun a : A => v (a : Ω)) hw'
  simp only [hy] at h
  change v (z - 1) = v ((w : Ω) * ((y : Ω) - 1)) at h
  rw [h, map_mul, hwv, one_mul]

/-- Principal `d`-th roots in `F^sep` are unique when `d` is a unit. -/
theorem eq_of_principal_pow_eq {d : ℕ} (hd : IsUnit (d : A)) {y y' : Ω} (h : y ^ d = y' ^ d)
    (hy : v (y - 1) < 1) (hy' : v (y' - 1) < 1) : y = y' := by
  let a : A := ⟨y, (value_eq_one_of_sub_one_lt F hy).le⟩
  let a' : A := ⟨y', (value_eq_one_of_sub_one_lt F hy').le⟩
  have ha : a - 1 ∈ maximalIdeal A := (mem_maximalIdeal_iff_lt v _).mpr hy
  have ha' : a' - 1 ∈ maximalIdeal A := (mem_maximalIdeal_iff_lt v _).mpr hy'
  have he : a ^ d = a' ^ d := Subtype.ext h
  exact congrArg Subtype.val (eq_of_pow_eq_of_sub_one_mem hd he ha ha')

end Separable

/-! ### Roots of unity of unit order -/

section RootsOfUnity

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "A" => sepClosureIntegers F

private local instance tameNormedField : NontriviallyNormedField F := localNormedField F
private local instance tameUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance tameComplete : CompleteSpace F := localNormedField_complete F

/-- A root of unity in `F^sep` whose order is a unit of the separable valuation ring lies in
the maximal unramified extension. -/
theorem mem_inertiaFixedField_of_pow_eq_one_of_isUnit {k : ℕ} (hk : IsUnit (k : A)) {x : Ω}
    (hx : x ^ k = 1) : x ∈ K := by
  have hk₀ : k ≠ 0 := by
    rintro rfl
    simp at hk
  rw [mem_inertiaFixedField_iff]
  intro σ hσ
  let a : extensionIntegers F Ω := ⟨x, mem_integers_of_pow_eq_one F hk₀ hx⟩
  have ha : a ^ k = 1 := Subtype.ext hx
  have h := (mem_separableInertia_iff F σ).mp hσ a
  have hσa : (integerAut F Ω σ a) ^ k = 1 := by rw [← map_pow, ha, map_one]
  have hk' : IsUnit (k : extensionIntegers F Ω) := hk
  have := eq_of_pow_eq_one_of_sub_mem hk' hσa ha
    (by rw [← residue_eq_zero_iff, map_sub, h, sub_self])
  exact congrArg Subtype.val this

/-- The maximal unramified extension contains a primitive `d`-th root of unity when `d` is a
unit of the separable valuation ring. -/
theorem exists_isPrimitiveRoot_inertiaFixedField {d : ℕ} (hd : IsUnit (d : A)) :
    ∃ ζ : K, IsPrimitiveRoot ζ d := by
  have : NeZero (d : Ω) := ⟨fun h => hd.ne_zero (Subtype.ext (by simpa using h))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω d
  have hK : ζ ∈ K := mem_inertiaFixedField_of_pow_eq_one_of_isUnit F hd hζ.pow_eq_one
  exact ⟨⟨ζ, hK⟩, IsPrimitiveRoot.of_map_of_injective (f := (K).val) hζ Subtype.val_injective⟩

end RootsOfUnity

/-! ### Tame extensions are Kummer extensions -/

section Kummer

private theorem tame_ramificationIdx_eq_finrank {R S : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Finite R S] [Module.Flat R S]
    [IsAlgClosed (ResidueField R)] :
    (maximalIdeal S).ramificationIdx R = Module.finrank R S := by
  classical
  let p := maximalIdeal R
  let q := maximalIdeal S
  let : q.LiesOver p := ⟨(maximalIdeal_comap (algebraMap R S)).symm⟩
  have hset : p.primesOver S = {q} :=
    IsLocalRing.primesOver_eq S (IsDiscreteValuationRing.not_a_field R)
  let q₀ : p.primesOver S := ⟨q, by rw [hset]; exact Set.mem_singleton q⟩
  let : Unique (p.primesOver S) := ⟨⟨q₀⟩, fun a => Subtype.ext (by
    exact Set.mem_singleton_iff.mp (hset ▸ a.property))⟩
  let : Fintype (p.primesOver S) := Fintype.ofSubsingleton q₀
  have hdeg : q.inertiaDeg R = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p q]
    change Module.finrank (ResidueField R) (ResidueField S) = 1
    let : Algebra.IsIntegral R (ResidueField S) := Algebra.IsIntegral.trans S
    let : Algebra.IsIntegral (ResidueField R) (ResidueField S) := Algebra.IsIntegral.tower_top R
    let e := AlgEquiv.ofBijective (Algebra.ofId (ResidueField R) (ResidueField S))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  have h := Ideal.sum_ramification_inertia_eq_finrank p S
  rw [Fintype.sum_unique] at h
  change q.ramificationIdx R * q.inertiaDeg R = _ at h
  simpa only [hdeg, mul_one] using h

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "A" => sepClosureIntegers F
local notation "v" => sepClosureValuation F
local notation "ν" => algebraicExtensionAddValuation F Ω

private local instance tameFixedDVR : IsDiscreteValuationRing O :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)

variable (L : IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [FiniteDimensional (inertiaFixedField F) L]

local notation "B" => ConnectedImage.integers F L

private local instance tameExtensionAlgebra : Algebra O L :=
  ((algebraMap K L).comp (algebraMap O K)).toAlgebra

private local instance tameExtensionTower : IsScalarTower O K L :=
  IsScalarTower.of_algebraMap_eq' rfl

private local instance tameIntegersTower : IsScalarTower O B L :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional K L] in
private theorem tameIntegers_map_injective : Function.Injective (algebraMap O B) :=
  fun _ _ h => Subtype.ext ((algebraMap K L).injective
    (congrArg (fun z : B => (z : L)) h))

private theorem tameIntegers_localHom : IsLocalHom (algebraMap O B) := by
  let : Module.Finite O B := IsIntegralClosure.finite O K L B
  exact (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral O B)).isLocalHom
    (tameIntegers_map_injective F L)

private theorem tameIntegers_dvr : IsDiscreteValuationRing B := by
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain O K L B
  let : IsLocalHom (algebraMap O B) := tameIntegers_localHom F L
  refine { not_a_field' := ?_ }
  intro h
  have hm := maximalIdeal_comap (algebraMap O B)
  rw [h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
    (tameIntegers_map_injective F L)] at hm
  exact (IsDiscreteValuationRing.not_a_field O) hm.symm

set_option maxHeartbeats 1900000 in
/-- A finite extension of the maximal unramified field has an integral element of value
`1 / [L : K]`. -/
private theorem tameUniformizer_power_value :
    ∃ ϖ : B, (Module.finrank K L) • ν ((ϖ : L) : Ω) = 1 := by
  let π := InducedTorusShallow.baseUniformizer F
  let : IsDiscreteValuationRing B := tameIntegers_dvr F L
  let : IsLocalHom (algebraMap O B) := tameIntegers_localHom F L
  let : IsAlgClosed (ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Module.Finite O B := IsIntegralClosure.finite O K L B
  let : Module.IsTorsionFree O L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((algebraMap K L).injective.comp (IsFractionRing.injective O K))
  let : Module.Free O B := IsIntegralClosure.module_free O K L _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hπ : algebraMap O B π ≠ 0 := (map_ne_zero_iff _ (tameIntegers_map_injective F L)).mpr
    (InducedTorusShallow.baseUniformizer_ne_zero F)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ hϖ
  have hmap : (maximalIdeal O).map (algebraMap O B) = (maximalIdeal B) ^ n := by
    rw [maximalIdeal_eq_span_depthUniformizer F, Ideal.map_span, Set.image_singleton,
      hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (Associated.symm ⟨u, by simpa only [mul_comm] using hu.symm⟩)
  have hn : (maximalIdeal B).ramificationIdx O = n := by
    let : (maximalIdeal B).LiesOver (maximalIdeal O) :=
      ⟨(maximalIdeal_comap (algebraMap O B)).symm⟩
    have hne : (maximalIdeal O).map (algebraMap O B) ≠ ⊥ := by
      rw [maximalIdeal_eq_span_depthUniformizer F, Ideal.map_span, Set.image_singleton]
      intro h
      exact hπ (Ideal.span_singleton_eq_bot.mp h)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (maximalIdeal O) (maximalIdeal B)
      hne, hmap]
    exact multiplicity_pow_self_of_prime
      (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field B) inferInstance) n
  have hDim : n = Module.finrank K L :=
    hn.symm.trans ((tame_ramificationIdx_eq_finrank (R := O) (S := B)).trans
      (IsIntegralClosure.rank O K L B))
  have hu₀ : ν (((u : B) : L) : Ω) = 0 := by
    change negativeLogValue (localLogScale F) (intermediateValuation F L ((u : B) : L)) = 0
    rw [(ConnectedImage.isUnit_integers_iff F L _).mp u.isUnit, negativeLogValue_one]
  refine ⟨ϖ, ?_⟩
  have h := congrArg (fun a : B => ν ((a : L) : Ω)) hu
  change ν ((π : K) : Ω) = ν ((((u : B) : L) : Ω) * (((ϖ : L) : Ω) ^ n)) at h
  rw [InducedTorusShallow.baseUniformizer_value, AddValuation.map_mul, AddValuation.map_pow,
    hu₀, zero_add, hDim] at h
  exact h.symm

/-- The polynomial `X ^ d - π` is irreducible over the maximal unramified field for every
`d > 0`, `π` the order-one uniformizer, by the Eisenstein criterion. -/
theorem irreducible_X_pow_sub_C_baseUniformizer {d : ℕ} (hd : d ≠ 0) :
    Irreducible (X ^ d - C (((InducedTorusShallow.baseUniformizer F : O)) : K)) := by
  let π : O := InducedTorusShallow.baseUniformizer F
  have hπ₀ : π ≠ 0 := InducedTorusShallow.baseUniformizer_ne_zero F
  have hπm : π ∈ maximalIdeal O := by
    rw [maximalIdeal_eq_span_depthUniformizer F]
    exact Ideal.subset_span (Set.mem_singleton _)
  let f : O[X] := X ^ d - C π
  have hmonic : f.Monic := monic_X_pow_sub_C π hd
  have hdeg : f.natDegree = d := natDegree_X_pow_sub_C
  have hE : f.IsEisensteinAt (maximalIdeal O) := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal O).ne_top ?_ ?_
    · intro n hn
      rw [hdeg] at hn
      have hnd : n ≠ d := hn.ne
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, hnd, ↓reduceIte, zero_sub]
      split_ifs
      · exact neg_mem hπm
      · simp
    · have h0d : (0 : ℕ) ≠ d := Ne.symm hd
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, h0d, ↓reduceIte, zero_sub]
      rw [maximalIdeal_eq_span_depthUniformizer F, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, dvd_neg]
      intro h
      have h₁ : π * π ∣ π * 1 := by simpa [pow_two] using h
      have h₂ : IsUnit π := isUnit_of_dvd_one ((mul_dvd_mul_iff_left hπ₀).mp h₁)
      exact hπm h₂
  have hirr : Irreducible f := hE.irreducible (maximalIdeal.isMaximal O).isPrime
    hmonic.isPrimitive (by rw [hdeg]; exact Nat.pos_of_ne_zero hd)
  have h : Irreducible (f.map (algebraMap O K)) :=
    hmonic.irreducible_iff_irreducible_map_fraction_map.mp hirr
  convert h using 1
  simp [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rfl

set_option maxHeartbeats 2600000 in
private theorem isGalois_and_isCyclic_of_isTamelyRamified
    (hL : IsTamelyRamifiedOverUnramifiedClosure F L) :
    IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) := by
  classical
  let d := Module.finrank K L
  have hd₀ : d ≠ 0 := Module.finrank_pos.ne'
  have hdA : IsUnit (d : A) :=
    isUnit_natCast_sepClosureIntegers F (not_dvd_finrank_of_tame F L hL)
  have hdΩ : NeZero (d : Ω) := ⟨fun h => hdA.ne_zero (Subtype.ext (by simpa using h))⟩
  let π : O := InducedTorusShallow.baseUniformizer F
  let πΩ : Ω := ((π : K) : Ω)
  have hπ₀ : πΩ ≠ 0 := by
    intro h
    exact InducedTorusShallow.baseUniformizer_ne_zero F (Subtype.ext (Subtype.ext h))
  obtain ⟨ϖ, hϖ⟩ := tameUniformizer_power_value F L
  let w : Ω := ((ϖ : L) : Ω)
  have hvw : v (w ^ d) = v πΩ := by
    apply value_eq_of_addValue_eq F
    rw [AddValuation.map_pow, hϖ]
    exact (InducedTorusShallow.baseUniformizer_value F).symm
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow hd₀, map_zero] at hvw
    exact hπ₀ ((Valuation.zero_iff _).mp hvw.symm)
  -- the unit `π / ϖ ^ d` of `O_L`
  let uL : L := algebraMap K L (π : K) * ((ϖ : L) ^ d)⁻¹
  have huΩ : ((uL : L) : Ω) = πΩ * (w ^ d)⁻¹ := rfl
  have huv : intermediateValuation F L uL = 1 := by
    change v ((uL : L) : Ω) = 1
    rw [huΩ, map_mul, map_inv₀, hvw, mul_inv_cancel₀]
    intro h
    exact hπ₀ ((Valuation.zero_iff _).mp h)
  let uB : B := ⟨uL, huv.le⟩
  have huB : IsUnit uB := (ConnectedImage.isUnit_integers_iff F L uB).mpr huv
  obtain ⟨b, t, m, hut, ht, hm, hb⟩ := exists_principal_and_torsion F L huB.unit
  let bΩ : Ω := (((b : B) : L) : Ω)
  let tΩ : Ω := (((t : B) : L) : Ω)
  have hbv : v (bΩ - 1) < 1 := (geometricValue_pos_iff F _).mp hb
  have hut' : πΩ * (w ^ d)⁻¹ = bΩ * tΩ := by
    rw [← huΩ]
    exact congrArg (fun z : Bˣ => (((z : B) : L) : Ω)) hut
  -- the principal root of `b` lies in `L`
  obtain ⟨c₁, hc₁, hc₁v⟩ := exists_principal_root hdA hbv
  have hc₁v' : v (c₁ - 1) < 1 := hc₁v ▸ hbv
  let : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  have hc₁L : c₁ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσb : σ bΩ = bΩ := (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ bΩ
      (((b : B) : L)).property
    apply eq_of_principal_pow_eq hdA
    · rw [← map_pow, hc₁, hσb]
    · have h₁ := Kottwitz.CompositumUniformizer.sepClosureValuation_map F
        (σ.restrictScalars F) (c₁ - 1)
      rw [map_sub, map_one, AlgEquiv.restrictScalars_apply] at h₁
      rw [h₁]
      exact hc₁v'
    · exact hc₁v'
  -- a root of the torsion part lies in `K`
  obtain ⟨c₂, hc₂⟩ := IsSepClosed.exists_pow_nat_eq tΩ d
  have htΩ : tΩ ^ m = 1 := by
    have h := congrArg (fun z : Bˣ => (((z : B) : L) : Ω)) ht
    simpa [tΩ] using h
  have hc₂K : c₂ ∈ K := by
    apply mem_inertiaFixedField_of_pow_eq_one_of_isUnit F (k := d * m)
    · rw [Nat.cast_mul]
      exact hdA.mul hm
    · rw [pow_mul, hc₂, htΩ]
  have hc₂L : c₂ ∈ L := L.algebraMap_mem ⟨c₂, hc₂K⟩
  -- the root `α = ϖ c₁ c₂` of `X ^ d - π`
  let α : L := (ϖ : L) * ⟨c₁, hc₁L⟩ * ⟨c₂, hc₂L⟩
  have hα : α ^ d = algebraMap K L (π : K) := by
    apply (algebraMap L Ω).injective
    change (w * c₁ * c₂) ^ d = πΩ
    rw [mul_pow, mul_pow, hc₁, hc₂]
    have h := hut'
    field_simp at h
    rw [h]
  have hirr := irreducible_X_pow_sub_C_baseUniformizer F hd₀
  have hmin : X ^ d - C (π : K) = minpoly K α :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C _ hd₀)
  have hadj : K⟮α⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), ← hmin,
      natDegree_X_pow_sub_C, IntermediateField.finrank_top']
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_inertiaFixedField F hdA
  have hK : (primitiveRoots d K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots (Nat.pos_of_ne_zero hd₀)).mpr hζ⟩
  let : IsSplittingField K L (X ^ d - C (π : K)) :=
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK hα hadj
  let : NeZero d := ⟨hd₀⟩
  exact ⟨isGalois_of_isSplittingField_X_pow_sub_C hK hirr L,
    isCyclic_of_isSplittingField_X_pow_sub_C hK hirr L⟩

/-- **Tame extensions of `F^ur` are Galois.** A finite tamely ramified extension `L` of the
maximal unramified field `K` inside `F^sep` is Galois over `K`: it is generated by a
`[L : K]`-th root of the uniformizer, and `K` contains the `[L : K]`-th roots of unity. -/
theorem isGalois_of_isTamelyRamified (hL : IsTamelyRamifiedOverUnramifiedClosure F L) :
    IsGalois K L :=
  (isGalois_and_isCyclic_of_isTamelyRamified F L hL).1

/-- The Galois group of a finite tamely ramified extension of `F^ur` is cyclic. -/
theorem isCyclic_of_isTamelyRamified (hL : IsTamelyRamifiedOverUnramifiedClosure F L) :
    IsCyclic (L ≃ₐ[K] L) :=
  (isGalois_and_isCyclic_of_isTamelyRamified F L hL).2

end Kummer

end Langlands.Geometry.Building
