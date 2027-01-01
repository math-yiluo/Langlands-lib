import Langlands.Stabilization.Local.Weighted.CoverMultiplicityStatement
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives

/-! # Lifting regular stable classes through a central covering -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- Projection after extension of scalars to the algebraic closure. -/
abbrev geometricProj :=
  rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map C.q)

local notation "ext" => rationalExtend F (AlgebraicClosure F)
local notation "tw" => StableRepresentatives.twistK

/-- Stable saturation of the chart and geometric adjoint and centralizer conditions. -/
structure StableChart : Prop where
  saturated : ∀ a : Regular S.α, a.val ∈ C.upstairs →
    ∀ y, geometricConjugate S.α a.val y → y ∈ C.upstairs
  centralExt : ∀ z : C.Z, ext G.G z.val ∈ Subgroup.center _
  adjoint : ∀ x, ∃ y, ∃ c ∈ Subgroup.center _, x = c * C.geometricProj y
  stabilizer : ∀ (a : Regular S.α) (p : Regular G.α) (z : C.Z),
    a.val ∈ C.upstairs → p.val = z.val * C.proj a.val → ∀ y,
    (tw G.α).conj (C.geometricProj y) (ext G.G p.val) = ext G.G p.val →
    (tw S.α).conj y (ext S.G a.val) = ext S.G a.val

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.5, the stable class bijection (1) and partition of rational representatives. -/
def CoverStableClassLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.StableChart → ∀ (a : Regular S.α) (p : Regular G.α) (z : C.Z),
    a.val ∈ C.upstairs → p.val = z.val * C.proj a.val →
    Set.BijOn (fun y => z.val * C.proj y) {y | geometricConjugate S.α a.val y}
      {x | geometricConjugate G.α p.val x} ∧
    (∀ y ∈ C.upstairs, geometricConjugate G.α p.val (z.val * C.proj y) ↔
      geometricConjugate S.α a.val y) ∧
    ∀ (R : StableRepresentatives G.α p) (A : StableRepresentatives S.α a),
      (∀ d ∈ A.reps, ∃! r, r ∈ R.reps ∧ C.liesOver z r d) ∧
      ∀ H : Regular S.α → ℂ,
        ∑ d ∈ A.reps, H d = ∑ r ∈ R.reps, ∑ d ∈ C.above z r A.reps, H d

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.geometricProj
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.StableChart
#check Langlands.Stabilization.Local.Weighted.CoverStableClassLaws
end Langlands.Stabilization.Local.Weighted
