import Langlands.Endoscopy.Weighted.IntegralUnitSteps
import Langlands.Endoscopy.Weighted.UnramifiedToralLattice
import Langlands.Endoscopy.Weighted.IntegralLeviOrbit
import Langlands.Endoscopy.Weighted.IntegralToralClasses
import Langlands.Endoscopy.Weighted.TransverseOrders

/-! # Transfer of the base counts for a unit Levi discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard CentralProjection RationalLie GeometricLie
open scoped ValuativeRel GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 13000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} {S M : Set D.I}
    {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace LocalLieFamily
variable {τ : Δ →* D.datum.Aut} {C : LocalLevi δ τ M} (U : LocalLieFamily C e)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (h : U.Integral) (hr : ∀ i ∈ M, ∀ j ∈ M, D.datum.reflectionPerm i j ∈ M)
    {b : RegularParameter δ τ M}

/-- Integral regular parameters at which the rational Levi discriminant is a unit. -/
def unitBaseLocus : Set (RegularParameter δ τ M) :=
  {b | b.Integral ∧ FML.ord F (lieDiscriminant F (U.y b)) = 0}

theorem mem_unitBaseLocus_iff (hz : toralOrbit M Z = b.val) :
    b ∈ U.unitBaseLocus ↔ b.Integral ∧ ∀ i ∈ M, ν (Z (D.datum.root i)) = 0 := by
  obtain ⟨_, hd⟩ := U.base_diagonalizes hz
  have hreg := toralRegular_of_toralOrbit b hz
  refine ⟨fun ⟨hb, ho⟩ => ⟨hb, ?_⟩, fun ⟨hb, hu⟩ => ⟨hb, hd.unit_discriminant hreg hu⟩⟩
  apply ToralPoint.unit_of_productOn ((b.integral_iff hz).mp hb)
  rw [← hd.discriminant hreg]
  simpa using LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K
    (n := 0) (x := lieDiscriminant F (U.y b)) (by simpa using ho)

include hw h hr

/-- Integral points in the geometric class at a unit Levi discriminant constitute
one orbit under the integral points of a toral Levi model. -/
theorem integralOrbit_of_unit (A : C.ToralModel) (hz : toralOrbit M Z = b.val)
    (hb : b.Integral) (hu : ∀ i ∈ M, ν (Z (D.datum.root i)) = 0) :
    IntegralOrbit A.levi (U.y b) := by
  have hd := U.unramified_of_unitSteps A p hw hr hz hb hu (U.unitSteps_le h A)
  have hreg := toralRegular_of_toralOrbit b hz
  exact A.integralOrbit_of_unramified hreg (hd.choose_spec.1.unit_discriminant hreg hu) hd

/-- The only contributing base class is the distinguished one. -/
theorem singleBaseOrbit_of_unit (hz : toralOrbit M Z = b.val) (hb : b.Integral)
    (hu : ∀ i ∈ M, ν (Z (D.datum.root i)) = 0) :
    U.SingleBaseOrbit h.pinning b (U.distinguished b) := by
  obtain ⟨A⟩ := C.exists_toralModel h.pinning
  exact U.singleBaseOrbit_of_integralOrbit h.pinning b A.levi A.inclusion A.closed
    (U.integralOrbit_of_unit p hw h hr A hz hb hu)

/-- On the unit base locus any class weight is evaluated at the distinguished class. -/
theorem baseCount_of_mem_unitBaseLocus (hs : U.Standard) (hb : b ∈ U.unitBaseLocus)
    (χ : LeviClasses (U.y b) → ℂ) :
    U.baseCount h.pinning hs b χ = χ (U.distinguished b) := by
  obtain ⟨_, hz, -⟩ := b.property.1
  obtain ⟨hi, hu⟩ := (U.mem_unitBaseLocus_iff hz).mp hb
  exact U.baseCount_of_single h.pinning hs b χ (U.singleBaseOrbit_of_unit p hw h hr hz hi hu)

end LocalLieFamily

/-- Base count transfer with exponent zero. For an integral parameter it suffices
that the root product in the original Levi be a unit. -/
theorem RootInduction.countTransfer_of_unit {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    (E : RootInduction ρ σ S M) (f : Δ →* Γ) {C : LocalLevi δ (σ.comp f) M}
    (U : LocalLieFamily C e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (h : U.Normalized)
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (b : RegularParameter δ (ρ.comp f) S) (hz : toralOrbit S Z = b.val)
    (hb : b.Integral) (hm : ν (Z.productOn M) = 0) : E.CountTransfer f U h Y b 0 := by
  have hint := (b.integral_iff hz).mp hb
  have hu := ToralPoint.unit_of_productOn hint hm
  have ho := E.localProjects f b Z hz
  have hx := U.singleBaseOrbit_of_unit p hw h.integral
    (fun i hi j hj => (E.levi_reflects i hi j).mpr hj) ho
    (((E.localImage f b).integral_iff ho).mpr hint) hu
  refine E.countTransfer_of_single f U b h Y hx
    (Y.U.singleBaseOrbit_of_unit p (fun hp => hw (hp.trans B.quotientChart.weyl_card_dvd))
      Y.normalized.integral ?_ (B.restrict.map_rep hz) ((B.restrict.integral_iff b).mpr hb) ?_)
  · exact fun i _ j _ => (B.roots _).mpr (B.index _).property
  · intro i hi
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
    exact hu _ (E.subset ((B.roots i).mp hi))

end Langlands.Endoscopy.Weighted
