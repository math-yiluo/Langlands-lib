import Langlands.Stabilization.Ordinary.Local.GermTransferFilter
import Langlands.Stabilization.Ordinary.Local.StableCentralizerSlice

/-! # Testing stable germs on single equisingular fibres -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Stable part of the entire local dual at a single semisimple parameter. -/
noncomputable def stableFibreAt {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F} (D : GermCentre M) (m : StableSource M)
    (a : D.param.T) : Submodule ℂ (Dist M.tests) :=
  geometricAt M.tests (classFilter D.index a) ⊓ stableDual M.tests (sourceRows M m)

/-- Stable finite-support decomposition, a sufficient test on nearby
fibres, and its converse under rational separation and orbit finiteness. -/
def StableGermFibreTestingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (m : StableSource M),
    (∀ U : Set D.param.T, supportedOn M.tests D.index U ⊓ stableDual M.tests (sourceRows M m) =
      ⨆ a ∈ U, stableFibreAt D m a) ∧
    (∀ Z : Submodule ℂ (Dist M.tests),
      (∀ᶠ a in 𝓝 D.c, a ∈ equisingularValues L D → stableFibreAt D m a ≤ Z) →
      ∀ᶠ δ in D.near (stableEquisingularSupport L m), δ ∈ Z) ∧
    (RationalGermCuts L D →
      (∀ a ∈ equisingularValues L D, Nonempty (OrbitRepresentatives M.α (D.param.fibre a))) →
      (∀ a ∈ equisingularValues L D, stableFibreAt D m a =
        stableSourceOver M m (D.param.fibre a)) ∧
      stableEquisingularSupport L m = ⨆ a ∈ equisingularValues L D, stableFibreAt D m a ∧
      ∀ Z : Submodule ℂ (Dist M.tests),
        (∀ᶠ δ in D.near (stableEquisingularSupport L m), δ ∈ Z) ↔
          ∀ᶠ a in 𝓝 D.c, a ∈ equisingularValues L D → stableFibreAt D m a ≤ Z)

end Langlands.Stabilization.Ordinary.Local
