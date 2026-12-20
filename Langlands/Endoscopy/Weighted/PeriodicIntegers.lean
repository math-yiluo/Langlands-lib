import Langlands.BaseChange.Unitary.LangFixedPoints
import Langlands.Galois.Local.SeparableUnramifiedCompletionMaps
import Mathlib.Data.Fintype.Pigeonhole

/-! # Periodic integers in the completed maximal unramified extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open Langlands.BaseChange.Unitary Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.LocalGalois.Separable.UnramifiedCompletion ValuativeRel
open scoped IntermediateField

private theorem normal_comparison {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Normal K E] (u v : E →+* L)
    (h : v.comp (algebraMap K E) = u.comp (algebraMap K E)) :
    ∃ σ : E ≃ₐ[K] E, ∀ x, u (σ x) = v x := by
  let : Algebra E L := u.toAlgebra
  let : Algebra K L := (u.comp (algebraMap K E)).toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : E →ₐ[K] L := { v with commutes' := fun x => DFunLike.congr_fun h x }
  exact ⟨f.restrictNormal' E, fun x => f.restrictNormal_commutes E x⟩

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

local instance : NontriviallyNormedField K := localNormedField K
local instance : IsUltrametricDist K := localNormedField_ultrametric K
local instance : CompleteSpace K := localNormedField_complete K
local instance : Algebra 𝒪[K] (fixedFieldIntegers K) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation K) (vA := fixedFieldValuation K)

theorem completion_injective : Function.Injective (integerToCompletion K) := by
  let : IsDiscreteValuationRing (fixedFieldIntegers K) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase K (fixedFieldValuesFromBase K)
  exact AdicCompletion.of_injective _ _

private def includeIntegers {E : IntermediateField K (SeparableClosure K)}
    (h : E ≤ inertiaFixedField K) : extensionIntegers K E →+* fixedFieldIntegers K where
  toFun x := ⟨IntermediateField.inclusion h (x : E), by
    change spectralNorm K (SeparableClosure K) (algebraMap E (SeparableClosure K) (x : E)) ≤ 1
    rw [← spectralNorm.eq_of_tower (L := SeparableClosure K)]
    exact x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Every integer fixed by a positive power of the completed Frobenius
comes from the canonical inclusion of unramified integers. -/
theorem mem_range_of_fixed {m : ℕ} (hm : 0 < m) {x : Integers K}
    (hx : ((arithmeticFrobenius K).toRingEquiv ^ m) x = x) :
    x ∈ Set.range (integerToCompletion K) := by
  obtain ⟨hD, -, -, -, hp⟩ := fixedPoints_arithmeticFrobenius_pow K
  obtain ⟨E, i, j, _, hu, hd, hg, -, -, -, hi, hj, -, hfixed, -⟩ := hp m hm
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (hd.symm ▸ hm)
  have hE := (finiteUnramifiedMaximality K E).mpr hu
  obtain ⟨a, rfl⟩ := (show x ∈ Set.range i from hfixed ▸ hx)
  let b := includeIntegers K hE
  let u := (integerToCompletion K).toRingHom.comp b
  have hinj : Function.Injective u := by
    refine (completion_injective K).comp ?_
    intro y z e
    exact Subtype.ext ((IntermediateField.inclusion hE).injective (congrArg Subtype.val e))
  let L := FractionRing (Integers K)
  let l := algebraMap (Integers K) L
  let v : E →+* L := IsFractionRing.map hinj
  have hv (y : extensionIntegers K E) : v y.val = l (u y) :=
    IsLocalization.map_eq (g := u) _ y
  have he : j.comp (algebraMap K E) = v.comp (algebraMap K E) := by
    apply IsFractionRing.ringHom_ext (A := baseIntegers K)
    intro y
    let z := algebraMap (baseIntegers K) (extensionIntegers K E) y
    change j z.val = v z.val
    rw [hj, hv, show i z = _ from hi y]
    rfl
  obtain ⟨σ, hσ⟩ := normal_comparison v j he
  let a' := Langlands.LocalGalois.integerAut K E σ a
  refine ⟨b a', IsFractionRing.injective (Integers K) L ?_⟩
  change l (u a') = l (i a)
  rw [← hv, ← hj]
  exact hσ a.val

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem finite_period {E : Type*} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (σ : E ≃ₐ[K] E) (x : E) : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
  let B := K⟮x⟯
  let : FiniteDimensional K B :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let f : ℕ → (B →ₐ[K] E) := fun n => (σ ^ n).toAlgHom.comp B.val
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (a b : ℕ) (hab : a < b) (heq : f a = f b) :
      ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = x := by
    have he' : (σ ^ a) x = (σ ^ b) x :=
      DFunLike.congr_fun heq ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    refine ⟨b - a, Nat.sub_pos_of_lt hab, (σ ^ a).injective ?_⟩
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, he']
  exact (lt_or_gt_of_ne hne).elim (fun h => aux m n h he) (fun h => aux n m h he.symm)

/-- Every unramified integer is periodic under arithmetic Frobenius. -/
theorem fixed_of_integer (y : fixedFieldIntegers K) :
    ∃ m : ℕ, 0 < m ∧ ((arithmeticFrobenius K).toRingEquiv ^ m)
      (integerToCompletion K y) = integerToCompletion K y := by
  let σ := (exists_fixedField_arithmeticFrobenius K).choose
  obtain ⟨m, hm, h⟩ := finite_period K σ y.val
  let a := Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut K σ
  have hpow (n : ℕ) : ((arithmeticFrobenius K).toRingEquiv ^ n) (integerToCompletion K y) =
      integerToCompletion K ((a ^ n) y) ∧
      (((a ^ n) y : fixedFieldIntegers K) : inertiaFixedField K) = (σ ^ n) y.val := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply,
        AlgEquiv.mul_apply, ih.1, ← ih.2]
      exact ⟨integerAut_algebraMap K σ _, rfl⟩
  exact ⟨m, hm, (hpow m).1.trans (congrArg (integerToCompletion K)
    (Subtype.ext ((hpow m).2.trans h)))⟩

/-- The unramified integers inside their completion. -/
def periodicIntegers : Subalgebra 𝒪[K] (Integers K) := (integerToCompletion K).range

theorem mem_periodicIntegers_iff (x : Integers K) : x ∈ periodicIntegers K ↔
    ∃ m : ℕ, 0 < m ∧ ((arithmeticFrobenius K).toRingEquiv ^ m) x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact fixed_of_integer K y
  · rintro ⟨m, hm, hx⟩
    exact mem_range_of_fixed K hm hx

end Langlands.Endoscopy.Weighted.Unramified
