import Langlands.Stabilization.Ordinary.Local.StableSliceGeneration

/-! # Coverage by a semisimple slice with locally finite fibres -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Localize regular coverage at each nearby parameter and transport
equisingular supports in the forward direction. Together these give
equality of the stable filters and an exact test on descended inputs. -/
def StableSliceCoverageStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}
    (P : StableCentralizerSlice D A m r) (L : SourceLevi X M) (N : SourceLevi Y R),
    let finiteCover := P.Covers ∧ ∃ K ∈ 𝓝 A.c, IsCompact K ∧
      ∀ a ∈ equisingularValues L D, (K ∩ P.S.parameter ⁻¹' {a}).Finite
    let reflects := ∀ᶠ b in 𝓝 A.c,
      P.S.parameter b ∈ equisingularValues L D → b ∈ equisingularValues N A
    (finiteCover → reflects → P.CoversNear L N) ∧
    ∀ (c : M.tests.Q →ₗ[ℂ] R.tests.Q), P.Realizes c →
      RationalGermCuts L D →
      (∀ a ∈ equisingularValues L D, Nonempty (OrbitRepresentatives M.α (D.param.fibre a))) →
      (∀ᶠ b in 𝓝 A.c, b ∈ equisingularValues N A → P.S.parameter b ∈ equisingularValues L D) →
      let H := A.near (stableEquisingularSupport N r)
      (∀ᶠ δ in H, c.dualMap δ ∈ stableEquisingularSupport L m) ∧
      (finiteCover → reflects → RationalGermCuts N A →
        (∀ b ∈ equisingularValues N A, Nonempty (OrbitRepresentatives R.α (A.param.fibre b))) →
        map c.dualMap H = D.near (stableEquisingularSupport L m) ∧
        ∀ {t : LocalTriplet X} (S : StableInputs t L), S.levi = m → ∀ (U : GermCentre X)
          (s : Dist M.tests →ₗ[ℂ] Dist X.tests),
          StableGermValues S D U s ↔
            ∀ᶠ δ in H, s (c.dualMap δ) ∈ stableSourceOver X S.ambient (U.param.fibre U.c))

end Langlands.Stabilization.Ordinary.Local
