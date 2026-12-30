import Langlands.Geometry.Building.TameDescent.TameLiftedFields
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedIntegers
import Langlands.Geometry.Building.TorusFiltration.TameGalois
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Mathlib.FieldTheory.PrimitiveElement

/-! # Lifting the tame extension to the inertia fixed fields -/

noncomputable section

universe u

open scoped NNReal ValuativeRel
open IsLocalRing
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.GaloisCohomology.Local Langlands.BruhatTits.IntegralModels

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building
namespace MaximalUnramified.TameLift

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [ValuativeExtension F l]
  [Algebra l (SeparableClosure F)] [IsScalarTower F l (SeparableClosure F)]
  (j : SeparableClosure F ≃ₐ[l] SeparableClosure l)

local notation "Ω" => SeparableClosure F
local notation "Ωₗ" => SeparableClosure l
local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers l

section Compositum

-- Use the Teichmüller generators with the given embedding of the abstract field l.
private local instance baseNormedField : NontriviallyNormedField F := localNormedField F
private local instance baseUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance upperNormedField : NontriviallyNormedField l := localNormedField l
private local instance upperUltrametric : IsUltrametricDist l := localNormedField_ultrametric l

local notation "qF" => Nat.card (IsLocalRing.ResidueField (baseIntegers F))
local notation "qL" => Nat.card (IsLocalRing.ResidueField (baseIntegers l))

omit [IsScalarTower F l Ω] in
private theorem teichSet_image_eq :
    j '' teichSet F = teichSet l := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation l) :=
    valuation_hasExtension F l
  let : Algebra 𝓀[F] 𝓀[l] :=
    (LocalFieldTheory.residueFieldMapOfValuationExtension F l).toAlgebra
  let d := Module.finrank 𝓀[F] 𝓀[l]
  have hd : 0 < d := Module.finrank_pos
  have hcard : qL = qF ^ d := by
    rw [Nat.card_congr (localResidueEquiv l).toEquiv,
      Nat.card_congr (localResidueEquiv F).toEquiv]
    exact Module.natCard_eq_pow_finrank («K» := 𝓀[F]) (V := 𝓀[l])
  ext y
  constructor
  · rintro ⟨x, ⟨m, hm, hx⟩, rfl⟩
    have hdiv : qF ^ m - 1 ∣ qL ^ m - 1 := by
      rw [hcard, ← pow_mul, Nat.mul_comm d m, pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (qF ^ m) 1 d
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨m, hm, by rw [hk, pow_mul, ← map_pow, hx, map_one, one_pow]⟩
  · rintro ⟨m, hm, hy⟩
    refine ⟨j.symm y, ⟨d * m, Nat.mul_pos hd hm, ?_⟩, j.apply_symm_apply y⟩
    apply j.injective
    rw [map_pow, j.apply_symm_apply, map_one]
    simpa only [hcard, ← pow_mul] using hy

private theorem compositum :
    (IntermediateField.adjoin l (K : Set Ω)).map j.toAlgHom = L := by
  have hchange : IntermediateField.adjoin l (inertiaFixedField F : Set (SeparableClosure F)) =
      IntermediateField.adjoin l (teichSet F) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      change inertiaFixedField F ≤ (IntermediateField.adjoin l (teichSet F)).restrictScalars F
      refine (inertiaFixedField_le_adjoin F).trans (IntermediateField.adjoin_le_iff.mpr ?_)
      exact fun _ hx => IntermediateField.subset_adjoin l _ hx
    · exact IntermediateField.adjoin.mono l _ _ (teichSet_subset_inertiaFixedField F)
  rw [hchange, IntermediateField.adjoin_map]
  change IntermediateField.adjoin l (j '' teichSet F) = inertiaFixedField l
  rw [teichSet_image_eq F l j, ← inertiaFixedField_eq_adjoin_teichSet l]

end Compositum

/-- The induced inclusion of maximal unramified fields for the chosen map
of separable closures. -/
private def fieldMap :
    inertiaFixedField F →+* inertiaFixedField l where
  toFun x := ⟨j x, by
    rw [← compositum F l j]
    exact ⟨x, IntermediateField.subset_adjoin l _ x.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' x y := Subtype.ext (map_mul j (x : SeparableClosure F) (y : SeparableClosure F))
  map_zero' := Subtype.ext (map_zero j)
  map_add' x y := Subtype.ext (map_add j (x : SeparableClosure F) (y : SeparableClosure F))

local notation "i" => fieldMap F l j

/-- Adjoining one primitive element of the finite extension suffices also over K. -/
private def compositumEquiv (β : l) (hβ : IntermediateField.adjoin F {β} = ⊤) :
    letI := (i).toAlgebra
    IntermediateField.adjoin K {algebraMap l Ω β} ≃ₐ[K] L := by
  let := (i).toAlgebra
  let f := IsScalarTower.toAlgHom F l Ω
  let M := IntermediateField.adjoin K {algebraMap l Ω β}
  let N := IntermediateField.adjoin l (K : Set Ω)
  have hβ' : f.fieldRange = IntermediateField.adjoin F {algebraMap l Ω β} := by
    rw [AlgHom.fieldRange_eq_map, ← hβ, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hfields : M.restrictScalars F = N.restrictScalars F := by
    change (IntermediateField.adjoin K {algebraMap l Ω β}).restrictScalars F =
      (IntermediateField.adjoin l (K : Set Ω)).restrictScalars F
    rw [IntermediateField.restrictScalars_adjoin_of_algEquiv (E := Ω) f.equivFieldRange rfl,
      IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_self, ← hβ',
      sup_comm]
  let ρ := IntermediateField.equivOfEq hfields
  let τ := (IntermediateField.equivMap N j.toAlgHom).trans
    (IntermediateField.equivOfEq (compositum F l j))
  exact AlgEquiv.ofRingEquiv (f := ρ.toRingEquiv.trans τ.toRingEquiv) fun _ => Subtype.ext rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [ValuativeExtension F l] in
private theorem intermediateSepClosure_map_base (x : F) :
    j (algebraMap F Ω x) = algebraMap l (SeparableClosure l) (algebraMap F l x) := by
  rw [IsScalarTower.algebraMap_apply F l Ω]
  exact j.commutes _

/-- Along an identification of separable closures over `l`, the spectral valuations
induce the same ordering on elements. -/
private theorem sepClosureValuation_le_iff (a b : Ω) :
    sepClosureValuation l (j a) ≤ sepClosureValuation l (j b) ↔
      sepClosureValuation F a ≤ sepClosureValuation F b := by
  let v := sepClosureValuation F
  let w := (sepClosureValuation l).comap j.toRingHom
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation l) :=
    valuation_hasExtension F l
  have hv : @ValuativeExtension F Ω _ _ _ (ValuativeRel.ofValuation v) _ := by
    refine @ValuativeExtension.mk F Ω _ _ _ (ValuativeRel.ofValuation v) _ (fun x y => ?_)
    change sepClosureValuation F (algebraMap F Ω x) ≤
      sepClosureValuation F (algebraMap F Ω y) ↔ x ≤ᵥ y
    rw [Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation F),
      (ValuativeRel.valuation F).vle_iff_le]
  have hw : @ValuativeExtension F Ω _ _ _ (ValuativeRel.ofValuation w) _ := by
    refine @ValuativeExtension.mk F Ω _ _ _ (ValuativeRel.ofValuation w) _ (fun x y => ?_)
    change sepClosureValuation l (j (algebraMap F Ω x)) ≤
      sepClosureValuation l (j (algebraMap F Ω y)) ↔ x ≤ᵥ y
    rw [intermediateSepClosure_map_base F l j x, intermediateSepClosure_map_base F l j y,
      Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation l),
      Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation F),
      (ValuativeRel.valuation F).vle_iff_le]
  have h := valuativeRel_eq_of_isAlgebraic F hv hw
  change (ValuativeRel.ofValuation w).vle a b ↔ (ValuativeRel.ofValuation v).vle a b
  rw [h]

/-- The induced inclusion of maximal unramified fields preserves the valuative relation. -/
private theorem map_valuation_isEquiv :
    ((valuation l).comap i).IsEquiv (valuation F) := by
  intro a b
  change valuation l (i a) ≤ valuation l (i b) ↔ valuation F a ≤ valuation F b
  rw [valuation_isEquiv l (i a) (i b), valuation_isEquiv F a b]
  exact sepClosureValuation_le_iff F l j a b

/-- Integrality of an element of the lower maximal unramified field is
equivalent to integrality of its image. -/
private theorem map_mem_integers_iff (a : K) :
    i a ∈ fixedFieldIntegers l ↔ a ∈ fixedFieldIntegers F := by
  rw [← mem_valuationSubring_iff l, ← mem_valuationSubring_iff F]
  change valuation l (i a) ≤ 1 ↔ valuation F a ≤ 1
  simpa only [Valuation.comap_apply, map_one] using
    map_valuation_isEquiv F l j a 1

/-- The corresponding map on the maximal unramified integer rings. -/
private def integerMap : fixedFieldIntegers F →+* fixedFieldIntegers l :=
  ((i).comp (fixedFieldIntegers F).subtype).codRestrict (fixedFieldIntegers l)
    (fun a => (map_mem_integers_iff F l j a).mpr a.property)


private theorem order_congr {k : Type*} [Field k] (v : Valuation k (WithZero (Multiplicative ℤ)))
    {a b : kˣ} (h : v (a : k) = v (b : k)) :
    IntegerValuation.order v a = IntegerValuation.order v b := by
  unfold IntegerValuation.order
  rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd, h]

private theorem map_base (x : F) :
    i (algebraMap F K x) = algebraMap l L (algebraMap F l x) :=
  Subtype.ext (intermediateSepClosure_map_base F l j x)

private theorem map_base_units (t : Fˣ) :
    Units.map (i).toMonoidHom (Units.map (algebraMap F K).toMonoidHom t) =
      Units.map (algebraMap l L).toMonoidHom (Units.map (algebraMap F l).toMonoidHom t) :=
  Units.ext (map_base F l j t)

private theorem exists_base_unit_same_value (a : Kˣ) :
    ∃ t : Fˣ, valuation F (a : K) = valuation F (algebraMap F K (t : F)) := by
  let := Langlands.LocalGalois.localNormedField F
  obtain ⟨b, hb⟩ := fixedFieldValuesFromBase F (a : K)
  have hb' : fixedFieldValuation F (algebraMap F K b) = ‖b‖₊ :=
    NNReal.eq (spectralNorm_extends («L» := SeparableClosure F) b)
  have h := (valuation_isEquiv F).eq_iff.mpr (hb.trans hb'.symm)
  have hb₀ : b ≠ 0 := by
    intro hb₀
    rw [hb₀, map_zero, map_zero] at h
    exact ((valuation F).ne_zero_iff.mpr a.ne_zero) h
  exact ⟨Units.mk0 b hb₀, h⟩

/-- The normalized unit order on maximal unramified fields scales by the
same ramification index as the order on the original local fields. -/
private theorem map_order {e : ℕ} (he : IsRamificationIndex F l e) (a : Kˣ) :
    IntegerValuation.order (valuation l) (Units.map (i).toMonoidHom a) =
      (e : ℝ) * IntegerValuation.order (valuation F) a := by
  obtain ⟨t, h₀⟩ := exists_base_unit_same_value F a
  let tK := Units.map (algebraMap F K).toMonoidHom t
  have h₁ := (map_valuation_isEquiv F l j).eq_iff.mpr h₀
  have hF : IntegerValuation.order (valuation F) a = IntegerValuation.order (valuation F) tK :=
    order_congr _ h₀
  have hL : IntegerValuation.order (valuation l) (Units.map (i).toMonoidHom a) =
      IntegerValuation.order (valuation l) (Units.map (i).toMonoidHom tK) :=
    order_congr _ h₁
  rw [hL, hF]
  unfold tK
  rw [map_base_units F l j, order_base_eq_localFieldOrder,
    order_base_eq_localFieldOrder]
  exact he t

section Integers

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

local notation "B" => baseIntegers F

/-- The upper integer ring is the integral closure of the lower integer ring
in the upper maximal unramified field. -/
private theorem integerMap_isIntegralClosure :
    letI : Algebra O L := ((i).comp (O).subtype).toAlgebra
    IsIntegralClosure O' O L := by
  let : Algebra O L := ((i).comp (O).subtype).toAlgebra
  let bK : B →+* K := (algebraMap F K).comp (algebraMap B F)
  let bO : B →+* O := (integerToFixedField F).comp
    (RingEquiv.subringCongr (localNormedField_integer F)).toRingHom
  let : Algebra B O := bO.toAlgebra
  let : Algebra B K := bK.toAlgebra
  let : Algebra B L := ((i).comp bK).toAlgebra
  let : IsScalarTower B O K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B O L := IsScalarTower.of_algebraMap_eq' rfl
  have hK : ∀ a : K, IsIntegral B a ↔ a ∈ O := by
    intro a
    rw [fixedFieldIntegers_eq]
    exact integral_iff_mem_spectralIntegers F K a
  let : Algebra.IsIntegral B O := ⟨fun a => by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom B O K)
      (IsFractionRing.injective O K)).mp
    exact (hK a).mpr a.property⟩
  have hcompat : (algebraMap L Ωₗ).comp (algebraMap B L) =
      j.toRingHom.comp (algebraMap B Ω) := by
    apply RingHom.ext
    intro a
    change j (algebraMap F Ω (a : F)) = j (algebraMap B Ω a)
    rfl
  have hL (a : L) : IsIntegral B a ↔ a ∈ O' := by
    let a₀ := j.symm (algebraMap L Ωₗ a)
    have ha : j a₀ = algebraMap L Ωₗ a := j.apply_symm_apply _
    have h₀ : IsIntegral B a ↔ IsIntegral B a₀ := by
      change (algebraMap B L).IsIntegralElem a ↔ (algebraMap B Ω).IsIntegralElem a₀
      rw [← RingHom.IsIntegralElem.map_iff (g := algebraMap L Ωₗ)
        (algebraMap L Ωₗ).injective, ← RingHom.IsIntegralElem.map_iff (g := j.toRingHom)
        j.injective, hcompat]
      exact iff_of_eq (congrArg (fun z => (j.toRingEquiv.toRingHom.comp
        (algebraMap B Ω)).IsIntegralElem z) ha.symm)
    rw [h₀, integral_iff_mem_spectralIntegers F Ω a₀, ← sepClosureIntegers_eq]
    change sepClosureValuation F a₀ ≤ 1 ↔ sepClosureValuation l (algebraMap L Ωₗ a) ≤ 1
    simpa only [ha, map_one] using (sepClosureValuation_le_iff F l j a₀ 1).symm
  refine ⟨IsFractionRing.injective O' L, fun {a} => ?_⟩
  constructor
  · intro ha
    exact ⟨⟨a, (hL a).mp (isIntegral_trans a ha)⟩, rfl⟩
  · rintro ⟨o, rfl⟩
    exact ((hL o).mpr o.property).tower_top

end Integers

private theorem value_eq_of_order_eq {k : Type*} [Field k]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (a b : kˣ)
    (h : IntegerValuation.order v a = IntegerValuation.order v b) :
    v (a : k) = v (b : k) := by
  unfold IntegerValuation.order at h
  have h' : IntegerValuation.orderUnits v a = IntegerValuation.orderUnits v b :=
    congrArg Multiplicative.ofAdd (Int.cast_injective (α := ℝ) h)
  change (WithZero.unitsWithZeroEquiv (Units.map v.toMonoidHom a))⁻¹ =
    (WithZero.unitsWithZeroEquiv (Units.map v.toMonoidHom b))⁻¹ at h'
  exact congrArg Units.val (WithZero.unitsWithZeroEquiv.injective (inv_injective h'))

/-- Matching normalized orders before rescaling gives matching values after
raising the upper element to the ramification index. -/
private theorem power_value {e : ℕ} (he : IsRamificationIndex F l e) (x : Lˣ) (a : Kˣ)
    (h : IntegerValuation.order (valuation l) x = IntegerValuation.order (valuation F) a) :
    fixedFieldValuation l ((x : L) ^ e) = fixedFieldValuation l (i (a : K)) := by
  apply (valuation_isEquiv l).eq_iff.mp
  change valuation l (↑(x ^ e) : L) = valuation l (↑(Units.map (i).toMonoidHom a) : L)
  apply value_eq_of_order_eq
  rw [map_order F l j he, ← h]
  simp only [IntegerValuation.order, map_pow, toAdd_pow, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast]

private theorem finite_cyclic [FiniteDimensional F l] [IsGalois F l]
    {e : ℕ} (he : IsRamificationIndex F l e) (htame : ¬ ringChar 𝓀[F] ∣ e) :
    letI : Algebra K L := (i).toAlgebra
    FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) := by
  let : Algebra K L := (i).toAlgebra
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element F l
  let M := IntermediateField.adjoin K {algebraMap l Ω β}
  let : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (algebraMap l Ω β))
  let E : M ≃ₐ[K] L := compositumEquiv F l j β hβ
  have hM : IsTamelyRamifiedOverUnramifiedClosure F M := by
    refine ⟨e, Nat.pos_of_ne_zero (fun h => htame (h ▸ dvd_zero _)), htame, ?_⟩
    intro x hx
    let u := Units.mk0 (E x) ((map_ne_zero_iff E E.injective).mpr hx)
    obtain ⟨t, ht⟩ := Plancherel.fieldOrderUnits_surjective F
      (IntegerValuation.orderUnits (valuation l) u)
    have ho : IntegerValuation.order (valuation l) u =
        IntegerValuation.order (valuation F) (Units.map (algebraMap F K).toMonoidHom t) := by
      rw [order_base_eq_localFieldOrder, localFieldOrder, ht]
      rfl
    have hv := power_value F l j he u _ ho
    change sepClosureValuation l ((j (x : Ω)) ^ e) =
      sepClosureValuation l (j (algebraMap F Ω (t : F))) at hv
    rw [← map_pow] at hv
    refine ⟨t, ?_⟩
    change sepClosureValuation F (x : Ω) ^ e = _
    rw [← map_pow]
    exact le_antisymm ((sepClosureValuation_le_iff F l j _ _).mp hv.le)
      ((sepClosureValuation_le_iff F l j _ _).mp hv.ge)
  let : IsGalois K M := isGalois_of_isTamelyRamified F M hM
  let : IsCyclic (M ≃ₐ[K] M) := isCyclic_of_isTamelyRamified F M hM
  exact ⟨E.toLinearEquiv.finiteDimensional, IsGalois.of_algEquiv E,
    isCyclic_of_surjective (AlgEquiv.autCongr E).toMonoidHom (AlgEquiv.autCongr E).surjective⟩

open private ramificationIdx_eq_finrank_local from Langlands.Geometry.Building.TorusFiltration.TameDegree

private theorem integer_degree {e : ℕ} (he : IsRamificationIndex F l e)
    (hfin : letI : Algebra K L := (i).toAlgebra; FiniteDimensional K L)
    (hgal : letI : Algebra K L := (i).toAlgebra; IsGalois K L) :
    letI : Algebra K L := (i).toAlgebra
    letI : Algebra O O' := (integerMap F l j).toAlgebra
    Module.Finite O O' ∧ Module.Projective O O' ∧ Module.finrank K L = e := by
  let : Algebra K L := (i).toAlgebra
  let : Algebra O O' := (integerMap F l j).toAlgebra
  let : Algebra O L := ((i).comp (O).subtype).toAlgebra
  let : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O O' L := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K L := hfin
  let : Algebra.IsSeparable K L := hgal.1
  let : IsDiscreteValuationRing O := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : IsDiscreteValuationRing O' := fixedFieldIntegersIsDVR_of_valuesFromBase l
    (fixedFieldValuesFromBase l)
  let : IsIntegralClosure O' O L := integerMap_isIntegralClosure F l j
  let : Module.IsTorsionFree O L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((i).injective.comp (IsFractionRing.injective O K))
  let : Module.Finite O O' := IsIntegralClosure.finite O K L O'
  let : Module.Free O O' := IsIntegralClosure.module_free O K L O'
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hinj : Function.Injective (algebraMap O O') :=
    fun _ _ h => Subtype.ext ((i).injective (congrArg (fun z : O' => (z : L)) h))
  let : IsLocalHom (algebraMap O O') :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral O O')).isLocalHom hinj
  let : IsAlgClosed (IsLocalRing.ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let π := InducedTorusShallow.baseUniformizer F
  let ϖ := InducedTorusShallow.baseUniformizer l
  have hv : fixedFieldValuation l ((ϖ ^ e : O') : L) =
      fixedFieldValuation l ((algebraMap O O' π : O') : L) :=
    power_value F l j he (baseUniformizerUnit l) (baseUniformizerUnit F)
      ((order_baseUniformizerUnit l).trans (order_baseUniformizerUnit F).symm)
  have hmap : (maximalIdeal O).map (algebraMap O O') = (maximalIdeal O') ^ e := by
    rw [maximalIdeal_eq_span_depthUniformizer F, Ideal.map_span, Set.image_singleton,
      maximalIdeal_eq_span_depthUniformizer l, Ideal.span_singleton_pow]
    ext z
    change z ∈ (Ideal.span {algebraMap O O' π} : Set O') ↔ z ∈ (Ideal.span {ϖ ^ e} : Set O')
    rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe,
      Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
    change fixedFieldValuation l (z : L) ≤ fixedFieldValuation l ((algebraMap O O' π : O') : L) ↔
      fixedFieldValuation l (z : L) ≤ fixedFieldValuation l ((ϖ ^ e : O') : L)
    rw [hv]
  have hn : (maximalIdeal O').ramificationIdx O = e := by
    let : (maximalIdeal O').LiesOver (maximalIdeal O) := ⟨(maximalIdeal_comap (algebraMap O O')).symm⟩
    have hne : (maximalIdeal O).map (algebraMap O O') ≠ ⊥ := by
      rw [maximalIdeal_eq_span_depthUniformizer F, Ideal.map_span, Set.image_singleton]
      intro h
      exact ((map_ne_zero_iff (algebraMap O O') hinj).mpr
        (InducedTorusShallow.baseUniformizer_ne_zero F)) (Ideal.span_singleton_eq_bot.mp h)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (maximalIdeal O) (maximalIdeal O') hne,
      hmap]
    exact multiplicity_pow_self_of_prime
      (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field O') inferInstance) e
  exact ((ramificationIdx_eq_finrank_local (R := O) (S := O')).trans
    (IsIntegralClosure.rank O K L O')).symm.trans hn

end MaximalUnramified.TameLift

open MaximalUnramified.TameLift

/-- Tame base change on the maximal unramified fields, with the induced
integer ring and depth comparison. -/
theorem exists_tameLiftedFields : TameLiftedFieldsStatement.{u} := by
  intro F _ _ _ _ l _ _ _ _ _ _ _ hval e he htame
  let : ValuativeExtension F l := ⟨hval⟩
  let f : l →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let : Algebra l (SeparableClosure F) := f.toRingHom.toAlgebra
  let : IsScalarTower F l (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let : IsSepClosure l (SeparableClosure F) :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable F l (SeparableClosure F)⟩
  let j := IsSepClosure.equiv l (SeparableClosure F) (SeparableClosure l)
  let K := inertiaFixedField F
  let L := inertiaFixedField l
  let A := fixedFieldIntegers F
  let S := fixedFieldIntegers l
  let : Algebra F L := Algebra.compHom L (algebraMap F l)
  let : IsScalarTower F l L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K L := (fieldMap F l j).toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun x => (map_base F l j x).symm
  obtain ⟨hfin, hgal, hcyc⟩ := finite_cyclic F l j he htame
  let : Algebra A S := (integerMap F l j).toAlgebra
  let : Algebra A L := ((fieldMap F l j).comp A.subtype).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hmod, hproj, hdeg⟩ := integer_degree F l j he hfin hgal
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hfin, hgal, hcyc,
    inferInstance, inferInstance, inferInstance, inferInstance, hmod, hproj, hdeg, map_order F l j he⟩

end Langlands.Geometry.Building
