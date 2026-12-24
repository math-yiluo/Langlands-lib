import Langlands.Stabilization.Local.Weighted.StableLocalization

/-! # Stable localization and central translation for MW III.7.6 -/

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

def StableLocalizationLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (M : SourceSpace F) (R : StableSource M),
    (∀ D : StableClassParameter M,
      (∀ V (hv : IsClopen V), ∀ δ ∈ stableSourceGeom M R, D.localize hv δ ∈ stableSourceGeom M R) ∧
      stableSourceGeom M R = ⨆ c, stableSourceOver M R (D.fibre c)) ∧
    ∀ (z : centralPoints M.G) (hz : CentralTranslation.Measures M z),
      (∀ (p : Regular M.α) (f : M.tests.Q),
        stableRow M.tests (sourceRows M R) p (CentralTranslation.invariantMap hz f) =
          stableRow M.tests (sourceRows M R) (CentralTranslation.regular M.α z p) f) ∧
      ∀ O, ∀ δ ∈ stableSourceOver M R O, (CentralTranslation.invariantMap hz).dualMap δ ∈
        stableSourceOver M R (CentralTranslation.move z.val O)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableLocalizationLaws
