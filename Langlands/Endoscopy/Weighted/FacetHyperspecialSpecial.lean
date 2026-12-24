import Langlands.Endoscopy.Weighted.FacetOppositeTriples
import Langlands.Endoscopy.Weighted.FacetSpecialReduction

/-! # Specialness of the origin for a test pinning, given integral fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {S : Set D.I} {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut}

/-- Let `C` be integral and let `a` be a test pinning of `C`. If every point of the integral
model `C.B` fixes the origin of the chart of an expansion, then the origin is special. -/
theorem TestPinning.special_zero_of_fixes {C : LocalLevi π ρ S} (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hfix : ∀ g ∈ C.B.integralPoints, e.chart.Fixes 0 g) : e.chart.Special 0 := by
  obtain ⟨T, hT, iT, hmax, hsub, hpair⟩ := a.exists_integralOppositeTriples hC e
  exact e.chart.special_of_integralOppositeFactorPairs 0 C.B hfix hmax hsub hpair

/-- The fixer statement implies the specialness statement. -/
theorem testSpecialStatement_of_testFixerStatement
    (hF : TestFixerStatement.{i,x,y,r,u,g}) : TestSpecialStatement.{i,x,y,r,u,g} :=
  fun hp hr C hC a _ e =>
    a.special_zero_of_fixes hC e fun g hg => (hF hp hr C hC a e g).mp hg

end Langlands.Endoscopy.Weighted.Facet
