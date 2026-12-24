import Langlands.Endoscopy.Weighted.AuxiliaryPlaceComparison
import Langlands.Endoscopy.Weighted.TransverseRationality

/-! # Auxiliary comparison from the two complementary order cases -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection
open scoped ValuativeRel

universe u t v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 16000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

omit [Finite Γ] in
theorem InducedDatum.restrict_unit_levi {R : Node S} (B : InducedDatum ρ R)
    (hr : R.val ∩ M = S) {Z : ToralPoint D (SeparableClosure K)}
    (hu : ToralPoint.UnitOutside K Z M) :
    ToralPoint.UnitOutside K (Z.comp B.restrict.e.toLinearMap) B.T := by
  intro j hj
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
  apply hu
  intro hm
  exact hj ((B.roots j).mpr (hr.le ⟨(B.index j).property, hm⟩))

namespace RootInduction.LocalData.AuxiliaryPlace
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {δ : UnramifiedQuotient K Γ} (X : L.AuxiliaryPlace hw hg hc δ)
  (he : InvariantFrame σ e) (b : RegularParameter δ ρ S)
  {Z : ToralPoint D (SeparableClosure K)} (hz : toralOrbit S Z = b.val) {m : ℂ}

include hz in
/-- Only roots outside the full Levi need be units. -/
def comparisonOfLeviUnit (hu : ToralPoint.UnitOutside K Z M) (hm : X.CommonMass b m) :
    (X.toAuxiliary he b).Comparison :=
  (X.toAuxiliary he b).comparisonOfConstant m hm.nonzero
    (X.data.U.constantOfMass_of_unit X.normalized.integral.pinning L.C.leviDirections he
      (X.data.character b) (E.projects b Z hz) hu hm.original)
    (fun j => (X.data.Ui j).constantOfMass_of_unit (X.induced j).integral.pinning
      (E.directions A L.C.leviDirections hc j) (he.induced E A j) (fun _ => 1)
      ((A j).restrict.map_rep hz) ((A j).restrict_unit_levi (E.row_inter j) hu) (hm.induced j))
    (fun N hn R hr =>
      let B := (L.lowerModel hw hg hc N R hr).datum
      let Y := X.lower N hn R hr
      Y.U.constantOfMass_of_unit Y.normalized.integral.pinning
        (B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))
        (B.invariant (he.twist E)) (fun _ => 1) (B.restrict.map_rep hz)
        (B.restrict_unit_levi ((L.C.invariantCut.cuts E).inter hr) hu) (hm.lower N hn R hr))

include hz in
/-- The only extra scalar test beyond the mass is on a transverse pair
whose root value descends to an element of order one. -/
theorem comparison_of_orders [CharP K p] (hb : b.Integral)
    (ho : LocalField.algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
      ToralPoint.TransverseOrders K Z M)
    (hm : X.CommonMass b m)
    (hv : ∀ i ∉ M, ToralPoint.Transverse K Z S i → ∀ x : K,
      algebraMap K (SeparableClosure K) x = Z (D.datum.root i) → FML.ord K x = 1 →
      ∃ z, X.CommonRootValue b i z) : Nonempty (X.toAuxiliary he b).Comparison := by
  rcases ho with hu | ht
  · exact ⟨X.comparisonOfLeviUnit he b hz
      ((ToralPoint.unitOutside_iff ((b.integral_iff hz).mp hb)).mpr hu) hm⟩
  obtain ⟨i, hi, hh, x, hx, hval⟩ := E.transverse_value_of_orders p hw hz hb L.C.invariantCut ht
  obtain ⟨z, hz'⟩ := hv i hi hh x hx hval
  exact ⟨X.comparisonOfTransverse he b hz hh hi hm hz'⟩

end RootInduction.LocalData.AuxiliaryPlace
end Langlands.Endoscopy.Weighted
