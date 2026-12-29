import Langlands.Endoscopy.Weighted.UnramifiedRootSupport
import Langlands.Endoscopy.Weighted.IntegralUnitSteps
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # Switching upper and lower coordinates of an unramified root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo Matrix
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence GroupScheme.LocalSplitCell
open GroupScheme.LinkedRootParametrization GroupScheme.CocharacterUniformizer PinnedTransition
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

section Matrices
variable {k : Type u} [Field k]
private theorem weyl_matrix : sl2Lower (-1 : k) * sl2Upper 1 * sl2Lower (-1) = sl2Weyl := by
  apply Subtype.ext
  change !![1, 0; (-1 : k), 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1] = !![0, 1; -1, 0]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem opposite_matrix (s : kˣ) :
    sl2Lower (s : k) * sl2Upper (-((s⁻¹ : kˣ) : k)) * sl2Weyl = sl2Diag s⁻¹ * sl2Upper (s : k) := by
  apply Subtype.ext
  change !![1, 0; (s : k), 1] * !![1, -((s⁻¹ : kˣ) : k); 0, 1] * !![0, 1; -1, 0] =
    !![((s⁻¹ : kˣ) : k), 0; 0, (((s⁻¹)⁻¹ : kˣ) : k)] * !![1, (s : k); 0, 1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem conjugate_matrix (s : k) :
    sl2Weyl * sl2Upper (-s) = sl2Lower s * sl2Weyl := by
  apply Subtype.ext
  change !![0, 1; -1, 0] * !![1, -s; 0, 1] = !![1, 0; s, 1] * !![0, 1; -1, 0]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
end Matrices

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "M₁" => baseChanged F (SeparableClosure F) C.M
local notation "pin" => C.P.toSplitPinning

namespace LocalLevi.ToralModel
variable (A : C.ToralModel) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "U" => A.levi.baseChangeUnramified.integralPoints
local notation "u₊" => A.unramifiedUpper r N

private theorem lower_exists (s : L) : ∃ y : rationalPoints M₀, towerPoint Ω C.M y =
    overField Ω C.M (fieldRootPoint (N.lowerMap r) (s : Ω)) := by
  apply exists_unramified_towerPoint
  intro σ hσ
  rw [A.lower_transport r N (π.inertia hσ), (mem_inertiaFixedField_iff F _).mp s.property σ hσ]

/-- The opposite root coordinate with the normalization of the same binary map. -/
def unramifiedLower (s : L) : rationalPoints M₀ := (A.lower_exists r N s).choose
local notation "u₋" => A.unramifiedLower r N

theorem unramifiedLower_spec (s : L) : towerPoint Ω C.M (u₋ s) =
    overField Ω C.M (fieldRootPoint (N.lowerMap r) (s : Ω)) :=
  (A.lower_exists r N s).choose_spec

/-- The Weyl element in these coordinates. -/
def unramifiedWeyl : rationalPoints M₀ := u₋ (-1) * u₊ 1 * u₋ (-1)
local notation "n₀" => A.unramifiedWeyl r N

theorem unramifiedWeyl_spec : towerPoint Ω C.M n₀ = overField Ω C.M (N.binary r sl2Weyl) := by
  rw [unramifiedWeyl, map_mul, map_mul, unramifiedLower_spec, unramifiedUpper_spec,
    ← weyl_matrix, map_mul (N.binary r), map_mul (N.binary r),
    N.binary_lower, N.binary_upper, map_mul, map_mul]
  rfl

theorem unramifiedWeyl_mem (h : C.Integral) : n₀ ∈ U := by
  rw [← towerPoint_mem_modelPoints_iff, unramifiedWeyl_spec, overField_mem_modelPoints_iff,
    N.binary_apply]
  change _ ∈ A.splitModel.integralPoints
  obtain ⟨I, hI, j, φ, hj, hm, hφ⟩ := A.exists_splitTorus
  have hw := r.weyl_mem A.splitModel (A.reductive.baseChange _) j hj hm φ hφ
    C.weylM (by simp) N.source (by simp) (A.primitive h N.source)
  rw [r.weylPoint_eq] at hw
  rw [← weyl_matrix, map_mul, map_mul, r.binary_lower, r.binary_upper]
  exact mul_mem (mul_mem N.mem.1 hw) (inv_mem N.mem.1)

theorem lower_eq_conj (s : L) : u₋ s = n₀ * u₊ (-s) * n₀⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply towerPoint_injective (L) C.M
  rw [map_mul, map_mul, unramifiedLower_spec, unramifiedWeyl_spec, unramifiedUpper_spec,
    ← N.binary_lower, ← N.binary_upper, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← conjugate_matrix]
  rfl

theorem unramifiedLower_integral_iff (h : C.Integral) (s : L) : u₋ s ∈ U ↔ 0 ≤ ν (s : Ω) := by
  have hw := A.unramifiedWeyl_mem r N h
  rw [A.lower_eq_conj, Subgroup.mul_mem_cancel_right _ (inv_mem hw),
    Subgroup.mul_mem_cancel_left _ hw, unramifiedUpper_integral_iff _ _ _ h]
  change 0 ≤ ν (-(s : Ω)) ↔ _
  rw [AddValuation.map_neg]

/-- Coroot evaluated on an unramified scalar, via the rank-one relation. -/
def unramifiedDiag (s : (L)ˣ) : rationalPoints M₀ :=
  u₋ (-((s⁻¹ : (L)ˣ) : L)) * u₊ s * u₋ (-((s⁻¹ : (L)ˣ) : L)) * n₀⁻¹
local notation "d₀" => A.unramifiedDiag r N

theorem unramifiedDiag_spec (s : (L)ˣ) : towerPoint Ω C.M (d₀ s) =
    overField Ω C.M (N.binary r (sl2Diag (Units.map (L).val.toMonoidHom s))) := by
  rw [unramifiedDiag, map_mul, map_inv, unramifiedWeyl_spec, mul_inv_eq_iff_eq_mul,
    ← map_mul, ← map_mul, ← sl2Lower_mul_sl2Upper_mul_sl2Lower, map_mul, map_mul,
    unramifiedLower_spec, unramifiedUpper_spec, ← map_mul, ← map_mul,
    map_mul (N.binary r), map_mul (N.binary r), N.binary_lower, N.binary_upper]
  rfl

theorem opposite_factor (s : (L)ˣ) :
    u₋ s * u₊ (-((s⁻¹ : (L)ˣ) : L)) * n₀ = d₀ s⁻¹ * u₊ s := by
  apply towerPoint_injective (L) C.M
  rw [map_mul, map_mul, map_mul, unramifiedWeyl_spec, unramifiedDiag_spec,
    unramifiedLower_spec, unramifiedUpper_spec, unramifiedUpper_spec, ← N.binary_upper,
    ← N.binary_upper, ← N.binary_lower, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul, map_inv]
  exact congrArg (overField Ω C.M)
    (congrArg (N.binary r) (opposite_matrix (Units.map (L).val.toMonoidHom s)))

theorem opposite_coset (h : C.Integral) (s : (L)ˣ) (hs : 0 ≤ ν (((s⁻¹ : (L)ˣ) : L) : Ω)) :
    (u₋ s)⁻¹ * (d₀ s⁻¹ * u₊ s) ∈ U := by
  rw [← opposite_factor, mul_assoc, inv_mul_cancel_left]
  refine mul_mem ?_ (A.unramifiedWeyl_mem r N h)
  rw [unramifiedUpper_integral_iff _ _ _ h]
  change 0 ≤ ν (-(((s⁻¹ : (L)ˣ) : L) : Ω))
  rwa [AddValuation.map_neg]

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
