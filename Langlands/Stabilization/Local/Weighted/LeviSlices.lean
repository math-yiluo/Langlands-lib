import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # Restricting a compact test after twisted conjugation -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local HarmonicAnalysis QuotientIntegration Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

private def pullbackConj {G X M Y : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [Group M] [TopologicalSpace M]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C) (g : G) :
    SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y where
  toFun f := by
    have hc := ParabolicChart.continuous_conj B P.ambient
    have hcont : Continuous (fun y => B.conj g (P.j y)) :=
      hc.comp (continuous_const.prodMk P.continuous_j)
    refine ⟨fun y => f (B.conj g (P.j y)), f.locallyConstant.comp_continuous hcont, ?_⟩
    have hK := f.hasCompactSupport.image
      (show Continuous (fun x => B.conj g⁻¹ x) from hc.comp (continuous_const.prodMk continuous_id))
    refine HasCompactSupport.intro ((P.product.isProperMap.isCompact_preimage hK).image
      continuous_fst) ?_
    intro y hy
    by_contra hn
    apply hy
    refine ⟨(y, 1), ⟨B.conj g (P.j y), subset_tsupport _ hn, ?_⟩, rfl⟩
    simp only [OneMemClass.coe_one, B.right_one, ParabolicChart.conj_inv_conj]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pull back the ambient test by the conjugated inclusion of the Levi space. -/
def conjugateLeviTest (L : SourceLevi X M) (g : rationalPoints X.G) :
    SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] SchwartzBruhat (rationalPoints M.G) :=
  pullbackConj L.L.chart g

/-- The group of Levi points inside the ambient rational group. -/
abbrev leviImage (L : SourceLevi X M) : Subgroup (rationalPoints X.G) :=
  L.L.chart.i.toMonoidHom.range

end Langlands.Stabilization.Local.Weighted
