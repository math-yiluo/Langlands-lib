import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedInertiaComparison
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Exact normalization along an unramified tower -/

noncomputable section

universe u v

open Langlands.LocalField Langlands.LocalGalois
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

/-- Ramification index one preserves the additive integer order on base elements. -/
theorem IsRamificationIndex.ord_algebraMap_of_index_one (h : IsRamificationIndex F l 1)
    (x : F) : FML.ord l (algebraMap F l x) = FML.ord F x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [FML.ord_of_ne_zero l ((map_ne_zero (algebraMap F l)).mpr hx),
    FML.ord_of_ne_zero F hx, h.normalizedValuation_map]

section Tower

variable {L : Type v} [Field L] [Algebra F L] [Algebra l L] [IsScalarTower F l L]
  [Algebra.IsAlgebraic F l] [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic l L]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
private local instance : NontriviallyNormedField l := localNormedField l
private local instance : IsUltrametricDist l := localNormedField_ultrametric l
private local instance : CompleteSpace l := localNormedField_complete l

private theorem additive_order_comparison (h : IsRamificationIndex F l 1) (x y : L) :
    algebraicExtensionAddValuation F L x ≤ algebraicExtensionAddValuation F L y ↔
      algebraicExtensionAddValuation l L x ≤ algebraicExtensionAddValuation l L y := by
  simp only [algebraicExtensionAddValuation, logAdditiveValuation_le_iff]
  exact (h.spectralValuation_isEquiv_tower (L := L)).le_iff_le

/-- Normalizing the additive valuation over `F` or over an index-one extension `l`
gives the same values throughout an algebraic tower. -/
theorem IsRamificationIndex.algebraicExtensionAddValuation_eq
    (h : IsRamificationIndex F l 1) (x : L) :
    algebraicExtensionAddValuation F L x = algebraicExtensionAddValuation l L x := by
  let v := algebraicExtensionAddValuation F L
  let w := algebraicExtensionAddValuation l L
  change v x = w x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
  rw [← ha, ← hb, WithTop.coe_eq_coe]
  apply eq_of_forall_rat_lt_iff_lt
  intro q
  obtain ⟨y, _, hy⟩ := FML.ord_surjective_nonzero F q.num
  let z := algebraMap F L y
  have hv : v z = ((q.num : ℝ) : WithTop ℝ) :=
    algebraicExtensionAddValuation_base_of_ord_eq F L hy
  have hw : w z = ((q.num : ℝ) : WithTop ℝ) := by
    change algebraicExtensionAddValuation l L (algebraMap F L y) = _
    rw [IsScalarTower.algebraMap_apply F l L]
    apply algebraicExtensionAddValuation_base_of_ord_eq
    rw [h.ord_algebraMap_of_index_one, hy]
  have hcmp : v (x ^ q.den) ≤ v z ↔ w (x ^ q.den) ≤ w z :=
    additive_order_comparison h _ _
  rw [v.map_pow, w.map_pow, ← ha, ← hb, hv, hw, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe,
    nsmul_eq_mul, nsmul_eq_mul] at hcmp
  have hden : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  rw [Rat.cast_def, div_lt_iff₀ hden, div_lt_iff₀ hden,
    mul_comm a, mul_comm b, ← not_le, ← not_le]
  exact not_congr hcmp

end Tower

section Closure

variable [FiniteDimensional F l] [Algebra l (SeparableClosure F)]
  [IsScalarTower F l (SeparableClosure F)]

/-- An identification of the two separable closures over `l` preserves the
normalized additive valuation for an index-one extension. -/
theorem IsRamificationIndex.separableClosureEquiv_addValuation
    (h : IsRamificationIndex F l 1) (e : SeparableClosure l ≃ₐ[l] SeparableClosure F)
    (x : SeparableClosure l) :
    algebraicExtensionAddValuation F (SeparableClosure F) (e x) =
      algebraicExtensionAddValuation l (SeparableClosure l) x := by
  let : Algebra.IsSeparable l (SeparableClosure F) :=
    Algebra.isSeparable_tower_top_of_isSeparable F l (SeparableClosure F)
  rw [h.algebraicExtensionAddValuation_eq]
  exact algebraicExtensionAddValuation_algHom l _ _ e.toAlgHom x

end Closure

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F

section Unramified

variable [FiniteDimensional F l] [Algebra l (SeparableClosure F)]
  [IsScalarTower F l (SeparableClosure F)] [Algebra l (inertiaFixedField F)]
  [IsScalarTower l (inertiaFixedField F) (SeparableClosure F)]

/-- The separable closures are identified over the finite unramified field. -/
def finiteUnramifiedSeparableClosureEquiv : Ωₗ ≃ₐ[l] Ωꜰ := by
  have : IsSepClosure l Ωꜰ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable F l Ωꜰ⟩
  exact IsSepClosure.equiv l Ωₗ Ωꜰ

/-- The two closure equivalences commute with inclusion of the inertia fields. -/
theorem IsRamificationIndex.inertiaFixedFieldEquiv_commutes
    (h : IsRamificationIndex F l 1) :
    (algebraMap Kꜰ Ωꜰ).comp (h.inertiaFixedFieldEquiv).toRingEquiv.toRingHom =
      (finiteUnramifiedSeparableClosureEquiv (F := F) (l := l)).toRingEquiv.toRingHom.comp
        (algebraMap Kₗ Ωₗ) := by
  apply RingHom.ext
  intro x
  rfl

end Unramified

end Langlands.Geometry.Building
