import Langlands.Galois.Local.SeparableUnramifiedCompositum
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData
import Langlands.Geometry.Building.TameDescent.RamificationTower
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Normalized orders after base change of the maximal unramified field -/

noncomputable section

universe u

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open scoped NNReal ValuativeRel
open Langlands.GaloisCohomology.Local
open Langlands.LocalGalois.Separable
open Langlands.LocalField

namespace Langlands.Geometry.Building.MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)

local notation "Ω" => SeparableClosure F
local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "i" => inertiaFixedFieldMap F L j

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L] in
private theorem intermediateSepClosure_map_base (x : F) :
    j (algebraMap F Ω x) = algebraMap L (SeparableClosure L) (algebraMap F L x) := by
  rw [IsScalarTower.algebraMap_apply F L Ω]
  exact j.commutes _

omit [FiniteDimensional F L] in
/-- Along an identification of separable closures over `L`, the spectral valuations
induce the same ordering on elements. -/
theorem sepClosureValuation_le_iff (a b : Ω) :
    sepClosureValuation L (j a) ≤ sepClosureValuation L (j b) ↔
      sepClosureValuation F a ≤ sepClosureValuation F b := by
  let v := sepClosureValuation F
  let w := (sepClosureValuation L).comap j.toRingHom
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) :=
    valuation_hasExtension F L
  have hv : @ValuativeExtension F Ω _ _ _ (ValuativeRel.ofValuation v) _ := by
    refine @ValuativeExtension.mk F Ω _ _ _ (ValuativeRel.ofValuation v) _ (fun x y => ?_)
    change sepClosureValuation F (algebraMap F Ω x) ≤
      sepClosureValuation F (algebraMap F Ω y) ↔ x ≤ᵥ y
    rw [Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation F),
      (ValuativeRel.valuation F).vle_iff_le]
  have hw : @ValuativeExtension F Ω _ _ _ (ValuativeRel.ofValuation w) _ := by
    refine @ValuativeExtension.mk F Ω _ _ _ (ValuativeRel.ofValuation w) _ (fun x y => ?_)
    change sepClosureValuation L (j (algebraMap F Ω x)) ≤
      sepClosureValuation L (j (algebraMap F Ω y)) ↔ x ≤ᵥ y
    rw [intermediateSepClosure_map_base F L j x, intermediateSepClosure_map_base F L j y,
      Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation L),
      Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation F),
      (ValuativeRel.valuation F).vle_iff_le]
  have h := valuativeRel_eq_of_isAlgebraic F hv hw
  change (ValuativeRel.ofValuation w).vle a b ↔ (ValuativeRel.ofValuation v).vle a b
  rw [h]

/-- The induced inclusion of maximal unramified fields preserves the valuative relation. -/
theorem inertiaFixedFieldMap_valuation_isEquiv :
    ((valuation L).comap i).IsEquiv (valuation F) := by
  intro a b
  change valuation L (i a) ≤ valuation L (i b) ↔ valuation F a ≤ valuation F b
  rw [valuation_isEquiv L (i a) (i b), valuation_isEquiv F a b]
  exact sepClosureValuation_le_iff F L j a b

/-- Integrality of an element of the lower maximal unramified field is
equivalent to integrality of its image. -/
theorem inertiaFixedFieldMap_mem_integers_iff (a : K) :
    i a ∈ fixedFieldIntegers L ↔ a ∈ fixedFieldIntegers F := by
  rw [← mem_valuationSubring_iff L, ← mem_valuationSubring_iff F]
  change valuation L (i a) ≤ 1 ↔ valuation F a ≤ 1
  simpa only [Valuation.comap_apply, map_one] using
    inertiaFixedFieldMap_valuation_isEquiv F L j a 1

/-- The corresponding map on the maximal unramified integer rings. -/
def inertiaFixedFieldIntegerMap : fixedFieldIntegers F →+* fixedFieldIntegers L :=
  ((i).comp (fixedFieldIntegers F).subtype).codRestrict (fixedFieldIntegers L)
    (fun a => (inertiaFixedFieldMap_mem_integers_iff F L j a).mpr a.property)

/-- The map of maximal unramified integer rings induces a map on residue fields. -/
instance inertiaFixedFieldIntegerMap_isLocalHom :
    IsLocalHom (inertiaFixedFieldIntegerMap F L j) := by
  let : Algebra K K' := (i).toAlgebra
  let : (fixedFieldValuation F).HasExtension (fixedFieldValuation L) := ⟨fun a b => by
    change sepClosureValuation F a ≤ sepClosureValuation F b ↔
      sepClosureValuation L (j a) ≤ sepClosureValuation L (j b)
    exact (sepClosureValuation_le_iff F L j a b).symm⟩
  change IsLocalHom (algebraMap (fixedFieldValuation F).valuationSubring
    (fixedFieldValuation L).valuationSubring)
  infer_instance

include j in
/-- Ramification preserves the residue characteristic of the maximal unramified fields. -/
theorem inertiaFixedFieldMap_residueChar :
    ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F)) =
      ringChar (IsLocalRing.ResidueField (fixedFieldIntegers L)) := by
  let : Algebra (IsLocalRing.ResidueField (fixedFieldIntegers F))
      (IsLocalRing.ResidueField (fixedFieldIntegers L)) :=
    (IsLocalRing.ResidueField.map (inertiaFixedFieldIntegerMap F L j)).toAlgebra
  exact Algebra.ringChar_eq _ _

private theorem order_congr {k : Type*} [Field k] (v : Valuation k (WithZero (Multiplicative ℤ)))
    {a b : kˣ} (h : v (a : k) = v (b : k)) :
    IntegerValuation.order v a = IntegerValuation.order v b := by
  unfold IntegerValuation.order
  rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd, h]

/-- Automorphisms of the upper field over the lower field preserve the upper
normalized order. They preserve the spectral valuation over the original
local field, which has the same ordering as the upper valuation. -/
theorem inertiaFixedFieldMap_order_galois :
    letI : Algebra K K' := (i).toAlgebra
    ∀ (σ : K' ≃ₐ[K] K') (a : K'ˣ),
      IntegerValuation.order (valuation L) (Units.map σ.toMonoidHom a) =
        IntegerValuation.order (valuation L) a := by
  let : Algebra K K' := (i).toAlgebra
  let : Algebra F K' := Algebra.compHom K' (algebraMap F K)
  let : IsScalarTower F K K' := IsScalarTower.of_algebraMap_eq' rfl
  let : NontriviallyNormedField F := Langlands.LocalGalois.localNormedField F
  let : IsUltrametricDist F := Langlands.LocalGalois.localNormedField_ultrametric F
  let : CompleteSpace F := Langlands.LocalGalois.localNormedField_complete F
  intro σ a
  let f : K' →ₐ[F] Ω :=
    { toRingHom := j.symm.toRingHom.comp (algebraMap K' (SeparableClosure L))
      commutes' := fun x => by
        change j.symm (j (algebraMap F Ω x)) = algebraMap F Ω x
        exact j.symm_apply_apply _ }
  let : Algebra.IsAlgebraic F K' := Algebra.IsAlgebraic.of_injective f f.injective
  have h (z : K') : sepClosureValuation F (f (σ z)) = sepClosureValuation F (f z) := by
    change Langlands.LocalGalois.spectralValuation F Ω (f (σ z)) =
      Langlands.LocalGalois.spectralValuation F Ω (f z)
    rw [spectralValuation_algHom F K' Ω f, spectralValuation_algHom F K' Ω f]
    exact spectralValuation_algHom F K' K' (σ.restrictScalars F).toAlgHom z
  have hval (x y : K') : valuation L x ≤ valuation L y ↔
      sepClosureValuation F (f x) ≤ sepClosureValuation F (f y) := by
    rw [valuation_isEquiv L x y, fixedFieldValuation_apply, fixedFieldValuation_apply]
    exact (by simpa only [show ∀ z : K', j (f z) = (z : SeparableClosure L) from
      fun z => j.apply_symm_apply _] using sepClosureValuation_le_iff F L j (f x) (f y))
  have ha : valuation L ((Units.map σ.toMonoidHom a : K'ˣ) : K') = valuation L (a : K') :=
    le_antisymm ((hval _ _).mpr (h a).le) ((hval _ _).mpr (h a).ge)
  exact order_congr _ ha

private theorem inertiaFixedFieldMap_base (x : F) :
    i (algebraMap F K x) = algebraMap L K' (algebraMap F L x) :=
  Subtype.ext (intermediateSepClosure_map_base F L j x)

private theorem inertiaFixedFieldMap_base_units (t : Fˣ) :
    Units.map (i).toMonoidHom (Units.map (algebraMap F K).toMonoidHom t) =
      Units.map (algebraMap L K').toMonoidHom (Units.map (algebraMap F L).toMonoidHom t) :=
  Units.ext (inertiaFixedFieldMap_base F L j t)

private theorem exists_base_unit_same_value (a : Kˣ) :
    ∃ t : Fˣ, valuation F (a : K) = valuation F (algebraMap F K (t : F)) := by
  let := Langlands.LocalGalois.localNormedField F
  obtain ⟨b, hb⟩ := fixedFieldValuesFromBase F (a : K)
  have hb' : fixedFieldValuation F (algebraMap F K b) = ‖b‖₊ :=
    NNReal.eq (spectralNorm_extends (L := SeparableClosure F) b)
  have h := (valuation_isEquiv F).eq_iff.mpr (hb.trans hb'.symm)
  have hb₀ : b ≠ 0 := by
    intro hb₀
    rw [hb₀, map_zero, map_zero] at h
    exact ((valuation F).ne_zero_iff.mpr a.ne_zero) h
  exact ⟨Units.mk0 b hb₀, h⟩

/-- The normalized unit order on maximal unramified fields scales by the
same ramification index as the order on the original local fields. -/
theorem inertiaFixedFieldMap_order {e : ℕ} (he : IsRamificationIndex F L e) (a : Kˣ) :
    IntegerValuation.order (valuation L) (Units.map (i).toMonoidHom a) =
      (e : ℝ) * IntegerValuation.order (valuation F) a := by
  obtain ⟨t, h₀⟩ := exists_base_unit_same_value F a
  let tK := Units.map (algebraMap F K).toMonoidHom t
  have h₁ := (inertiaFixedFieldMap_valuation_isEquiv F L j).eq_iff.mpr h₀
  have hF : IntegerValuation.order (valuation F) a = IntegerValuation.order (valuation F) tK :=
    order_congr _ h₀
  have hL : IntegerValuation.order (valuation L) (Units.map (i).toMonoidHom a) =
      IntegerValuation.order (valuation L) (Units.map (i).toMonoidHom tK) :=
    order_congr _ h₁
  rw [hL, hF]
  unfold tK
  rw [inertiaFixedFieldMap_base_units F L j, order_base_eq_localFieldOrder,
    order_base_eq_localFieldOrder]
  exact he t

local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "ν'" => algebraicExtensionAddValuation L (SeparableClosure L)

omit [FiniteDimensional F L] in
/-- Every finite additive value in the separable closure scales by the
ramification index when valuation normalization changes to the upper field. -/
theorem sepClosure_addValuation_scale {e : ℕ} (he : IsRamificationIndex F L e)
    {x : Ω} {r : ℝ} (hx : ν x = (r : WithTop ℝ)) :
    ν' (j x) = (((e : ℝ) * r : ℝ) : WithTop ℝ) := by
  have hx₀ : x ≠ 0 := (ν).ne_top_iff.mp (by rw [hx]; exact WithTop.coe_ne_top)
  let D := IntermediateField.adjoin F {x}
  let E := IntermediateField.normalClosure F D Ω
  have hxE : x ∈ E :=
    IntermediateField.le_normalClosure D (IntermediateField.subset_adjoin F {x} rfl)
  let y : E := ⟨x, hxE⟩
  let : FiniteDimensional F D :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : FiniteDimensional F E := inferInstanceAs
    (FiniteDimensional F ↥(IntermediateField.normalClosure F D Ω))
  let : IsGalois F E := IsGalois.normalClosure F D Ω
  let n := Module.finrank F E
  have hn : (0 : ℝ) < n := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F E)
  let a := Units.map (Algebra.norm F) (Units.mk0 y (fun h => hx₀ (congrArg Subtype.val h)))
  have hy : algebraicExtensionAddValuation F E y = (r : WithTop ℝ) :=
    (algebraicExtensionAddValuation_algHom F E Ω E.val y).symm.trans hx
  have hnorm : ν (algebraMap F Ω (a : F)) = ν (x ^ n) := by
    rw [(ν).map_pow, hx]
    have h := algebraicExtensionAddValuation_norm F E y
    rw [hy, ← algebraicExtensionAddValuation_algHom F E Ω E.val] at h
    exact h
  have hle (z w : Ω) : ν' (j z) ≤ ν' (j w) ↔ ν z ≤ ν w := by
    simp only [algebraicExtensionAddValuation, logAdditiveValuation_le_iff]
    exact sepClosureValuation_le_iff F L j w z
  have hnorm' : ν' (j (algebraMap F Ω (a : F))) = ν' (j (x ^ n)) :=
    le_antisymm ((hle _ _).mpr hnorm.le) ((hle _ _).mpr hnorm.ge)
  let aL := Units.map (algebraMap F L).toMonoidHom a
  have ha :
      ((Plancherel.fieldOrderUnits L aL).toAdd : ℝ) =
        (e : ℝ) * ((Plancherel.fieldOrderUnits F a).toAdd : ℝ) := he a
  have hr : ((Plancherel.fieldOrderUnits F a).toAdd : ℝ) = (n : ℝ) * r := by
    rw [algebraicExtensionAddValuation_base_unit, (ν).map_pow, hx, ← WithTop.coe_nsmul,
      WithTop.coe_eq_coe, nsmul_eq_mul] at hnorm
    exact hnorm
  have hjx₀ : j x ≠ 0 := by simpa only [map_zero] using j.injective.ne hx₀
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((ν').ne_top_iff.mpr hjx₀)
  have hbase : ν' (algebraMap L (SeparableClosure L) (algebraMap F L (a : F))) =
      (((Plancherel.fieldOrderUnits L aL).toAdd : ℝ) : WithTop ℝ) :=
    algebraicExtensionAddValuation_base_unit L (SeparableClosure L) aL
  rw [intermediateSepClosure_map_base, hbase,
    map_pow, (ν').map_pow, ← ht, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul,
    ha, hr, mul_left_comm (e : ℝ) (n : ℝ) r] at hnorm'
  rw [← ht, mul_left_cancel₀ hn.ne' hnorm']

omit [FiniteDimensional F L] in
/-- Geometric depth inequalities pull back with the ramification scale. -/
theorem sepClosure_addValuation_depth_iff {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (x : Ω) (r : ℝ) :
    ((((e : ℝ) * r : ℝ) : WithTop ℝ) ≤ ν' (j x)) ↔ ((r : WithTop ℝ) ≤ ν x) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr hx)
  rw [sepClosure_addValuation_scale F L j he ht.symm, ← ht, WithTop.coe_le_coe, WithTop.coe_le_coe]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast he₀)

end Langlands.Geometry.Building.MaximalUnramified
