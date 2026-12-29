import Langlands.Endoscopy.Weighted.PairNormalTransport
import Langlands.Endoscopy.Weighted.PairPoleCoordinates
import Langlands.Endoscopy.Weighted.TameStage

/-! # Integral and simple-pole cosets for the unramified pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000


namespace LocalLieFamily.PairPositions

section Coset
variable {H : Type*} [Group H] {K : Subgroup H} {x y z : H}

theorem coset_trans (h : x⁻¹ * y ∈ K) (h' : y⁻¹ * z ∈ K) : x⁻¹ * z ∈ K := by
  have e := K.mul_mem h h'
  rwa [mul_assoc, mul_inv_cancel_left] at e

theorem coset_symm (h : x⁻¹ * y ∈ K) : y⁻¹ * x ∈ K := by
  simpa only [mul_inv_rev, inv_inv] using K.inv_mem h

theorem coset_mul_left (a : H) (h : x⁻¹ * y ∈ K) : (a * x)⁻¹ * (a * y) ∈ K := by
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private theorem remove_diagonal {a b s t : H} (hs : Commute s (a⁻¹ * b))
    (ht : s * t⁻¹ ∈ K) (h : (a * s⁻¹)⁻¹ * (b * t⁻¹) ∈ K) : a⁻¹ * b ∈ K := by
  rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc a⁻¹, ← mul_assoc, hs.eq, mul_assoc,
    K.mul_mem_cancel_right ht] at h
  exact h

private theorem conjugate_sub (n a b : H) :
    (n * a * n⁻¹)⁻¹ * (n * b * n⁻¹) = n * (a⁻¹ * b) * n⁻¹ := by group

end Coset

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

/-- A nonzero parameter of valuation exactly minus one in the inertia fixed field. -/
structure PoleParameter (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  unit : (inertiaFixedField F)ˣ
  ord : LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
    (unit.val : SeparableClosure F) = ((-1 : ℝ) : WithTop ℝ)

namespace PoleParameter

theorem cases_of_bound {s : L} (hs : 0 ≤ ν (s : Ω) + 1) :
    0 ≤ ν (s : Ω) ∨ ∃ t : PoleParameter F, t.unit.val = s := by
  by_cases h : (s : Ω) = 0
  · left
    rw [h, AddValuation.map_zero]; exact le_top
  obtain ⟨m, hm⟩ := exists_int_addValuation_of_mem_inertiaFixedField s.property h
  by_cases hn : 0 ≤ m
  · left
    rw [hm, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact_mod_cast hn
  rw [hm, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_le_coe] at hs
  have hi : (0 : ℤ) ≤ m + 1 := by exact_mod_cast hs
  right
  refine ⟨⟨Units.mk0 s (fun e => h (congrArg (L).val e)), ?_⟩, rfl⟩
  change ν (s : Ω) = _
  rw [hm, show m = -1 by omega]
  norm_num

theorem inv_ord (s : PoleParameter F) : ν ((s.unit⁻¹).val : Ω) = 1 := by
  rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv, AddValuation.map_inv, s.ord,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, neg_neg, WithTop.coe_one]

theorem bound (s : PoleParameter F) : 0 ≤ ν (s.unit.val : Ω) + 1 := by
  rw [s.ord, ← WithTop.coe_one, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]

theorem neg (s : PoleParameter F) : ¬ 0 ≤ ν (s.unit.val : Ω) := by
  rw [s.ord, ← WithTop.coe_zero, WithTop.coe_le_coe]
  norm_num

end PoleParameter

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
local notation "d₀" => A.unramifiedCoroot D₀.maps D₀.lift
local notation "u₊" => A.unramifiedUpper D₀.maps D₀.lift
local notation "u₋" => A.unramifiedLower D₀.maps D₀.lift

/-- Representative in the opposite root subgroup at a simple pole. -/
def lower (s : PoleParameter F) : G₀ := u₋ s.unit.val

theorem lower_upper (a : G₀) (s : PoleParameter F) :
    (a * D₀.lower s)⁻¹ * (a * (d₀ s.unit)⁻¹ * D₀.upper s.unit.val) ∈ K₀ := by
  rw [mul_assoc, ← map_inv]
  apply coset_mul_left
  apply A.opposite_coset D₀.maps D₀.lift D₀.integral
  rw [s.inv_ord]; exact zero_le_one

theorem upper_lower (a : G₀) (s : PoleParameter F) :
    (a * D₀.upper s.unit.val)⁻¹ * (a * d₀ s.unit * D₀.lower s) ∈ K₀ := by
  have h := D₀.lower_upper (a * d₀ s.unit) s
  rw [mul_inv_cancel_right] at h
  exact coset_symm h

theorem lower_projection {a b : G₀} (ha : a ∈ T₀) (hb : b ∈ T₀)
    (s t : PoleParameter F) (hk : (a * D₀.lower s)⁻¹ * (b * D₀.lower t) ∈ K₀) :
    a⁻¹ * b ∈ K₀ := by
  have hs : d₀ s.unit ∈ T₀ := A.unramifiedDiag_torus D₀.maps D₀.lift _
  have ht : d₀ t.unit ∈ T₀ := A.unramifiedDiag_torus D₀.maps D₀.lift _
  have h := coset_trans (coset_symm (D₀.lower_upper a s)) (coset_trans hk (D₀.lower_upper b t))
  apply remove_diagonal (s := d₀ s.unit) (t := d₀ t.unit)
    (LocalLevi.unramified_torus_commute hs ((T₀).mul_mem ((T₀).inv_mem ha) hb)) _
    (D₀.projection ((T₀).mul_mem ha ((T₀).inv_mem hs))
      ((T₀).mul_mem hb ((T₀).inv_mem ht)) _ _ h)
  rw [← map_inv, ← map_mul]
  apply A.unramifiedDiag_integral D₀.maps D₀.lift
  rw [Units.val_mul, IntermediateField.coe_mul, AddValuation.map_mul, s.ord, t.inv_ord,
    ← WithTop.coe_one, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]

theorem lower_fibre (a : G₀) (s t : PoleParameter F) :
    (a * D₀.lower s)⁻¹ * (a * D₀.lower t) ∈ K₀ ↔
      0 ≤ ν ((t.unit.val - s.unit.val : L) : Ω) := by
  have hw := A.unramifiedWeyl_mem D₀.maps D₀.lift D₀.integral
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, lower, lower, A.lower_eq_conj,
    A.lower_eq_conj, conjugate_sub, Subgroup.mul_mem_cancel_right _ (inv_mem hw),
    Subgroup.mul_mem_cancel_left _ hw, A.unramifiedUpper_sub,
    A.unramifiedUpper_integral_iff _ _ D₀.integral,
    show -t.unit.val - -s.unit.val = -(t.unit.val - s.unit.val) by abel,
    IntermediateField.coe_neg, AddValuation.map_neg]

theorem lower_disjoint {a b : G₀} (ha : a ∈ T₀) (hb : b ∈ T₀) (s : PoleParameter F) :
    a⁻¹ * (b * D₀.lower s) ∉ K₀ := by
  intro hk
  have hd : d₀ s.unit ∈ T₀ := A.unramifiedDiag_torus D₀.maps D₀.lift _
  have hu := coset_trans hk (D₀.lower_upper b s)
  have h0 : a⁻¹ * (a * D₀.upper 0) ∈ K₀ := by
    rw [inv_mul_cancel_left, upper, A.unramifiedUpper_integral_iff _ _ D₀.integral,
      IntermediateField.coe_zero, AddValuation.map_zero]
    exact le_top
  have hp := D₀.projection ha ((T₀).mul_mem hb ((T₀).inv_mem hd)) _ _
    (coset_trans (coset_symm h0) hu)
  rw [← mul_assoc, Subgroup.mul_mem_cancel_left _ hp, upper,
    A.unramifiedUpper_integral_iff _ _ D₀.integral] at hu
  exact s.neg hu

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
