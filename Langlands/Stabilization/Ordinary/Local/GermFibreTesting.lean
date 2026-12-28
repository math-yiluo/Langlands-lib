import Langlands.Stabilization.Ordinary.Local.GermSupportCut
import Langlands.Stabilization.Local.Weighted.TransferFibres
import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Testing a linear germ condition one parameter at a time -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Testing a submodule condition on nearby distributions reduces to testing the
entire space over each nearby allowed value. In stable parameters this space is
the geometric space over the semisimple fibre. -/
def GermFibreTestingStatement : Prop :=
  (∀ (A : Tests.{0,0}) (X T : Type) [TopologicalSpace T] [ZeroDimensionalSpace T]
    [T2Space T] (P : ClopenTests A X T) (C Ω : Set T) (Z : Submodule ℂ (Dist A)),
    (∀ᶠ δ in equisingularNear A P.index C Ω, δ ∈ Z) ↔
      ∀ c ∈ C, ∀ᶠ a in 𝓝 c, a ∈ Ω → P.supported {a} ≤ Z) ∧
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Y : StableSpace F) (P : StableFibres Y)
    (C Ω : Set P.T) (Z : Submodule ℂ (Dist Y.tests)),
    (∀ᶠ δ in equisingularNear Y.tests (stableTests Y.s P.Q).index C Ω, δ ∈ Z) ↔
      ∀ c ∈ C, ∀ᶠ a in 𝓝 c, a ∈ Ω → P.over a ≤ Z

end Langlands.Stabilization.Ordinary.Local
