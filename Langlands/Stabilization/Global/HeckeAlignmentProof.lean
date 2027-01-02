import Langlands.Stabilization.Global.HeckeAlignment

/-! # Recursive alignment of ordinary tests and twisted transfers -/

set_option autoImplicit false

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe r u v w

/-- Linked ordinary charts align each test recursively. A twisted source chart
then gives an aligned match whose residuals sum to the stable source trace
under the ordinary inputs. -/
theorem heckeAlignment : HeckeAlignmentStatement.{r,u,v,w} := by
  intro F _ _ Idx A D P h
  constructor
  · intro i hq φ
    exact ⟨h.aligned i hq _ _ ⟨φ, rfl, rfl⟩, fun hd => h.stable hd i hq φ⟩
  intro X _ _ K ram I T S B R N hB hchart
  have transfer : R.Transfers := by
    intro j f φ hφ V g hm
    obtain ⟨L, hamb, hsrc⟩ := hchart j
    obtain ⟨y, hread, horb⟩ := hsrc g
    have hclass := ((B.source j).tests.inputs.matches_iff _ _).mp hm.adelic
    refine ⟨y, ?_, h.aligned _ _ _ _ hread⟩
    exact (hamb f φ hφ).trans ((congrArg L hclass).symm.trans horb.symm)
  refine ⟨fun j _ he => R.orbitalCharts_of_linked h hB (hchart j) he, transfer, ?_⟩
  intro hd j f φ hφ V g hm
  obtain ⟨y, hy, halign⟩ := transfer j f φ hφ V g hm
  have laws : HeckeRegroup.Laws.{v,w,0} :=
    ⟨heckeRegroup, heckeSize, adelicUnitSum, adelicLevelSum, adelicLevelSum,
      adelicTransferRealization, adelicDiscreteDecomposition⟩
  exact ⟨y, hy, (heckeOrdinarySum laws heckeComponent heckeProper heckeDictionary D hd).1
    (R.site j) y (sourceTest B j g) halign⟩

end Langlands.Stabilization.Global
