import Langlands.Stabilization.Ordinary.Local.StableGermFibreTesting
import Langlands.Stabilization.Ordinary.Local.StableSliceTransport

/-! # Generation of the stable equisingular filter by descent -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M Y R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}

namespace StableCentralizerSlice
variable (P : StableCentralizerSlice D A m r)

/-- Every sufficiently near regular stable row can be read in an arbitrarily
small neighbourhood of the specified set of slice parameters. -/
def CoversAt (a : D.param.T) (B : Set A.param.T) : Prop :=
  ∀ V ∈ 𝓝ˢ B, ∀ᶠ i in classFilter D.index a, ∃ p : P.S.locus, A.index p.val ∈ V ∧
    ∃ u : ℂˣ, stableRow M.tests (sourceRows M m) i =
      (u : ℂ) • stableRow M.tests (sourceRows M m) (P.S.ambient p)

/-- The finite sets covering allowed parameters can be taken arbitrarily
near the origin in the equisingular centralizer locus. -/
def CoversNear (L : SourceLevi X M) (N : SourceLevi Y R) : Prop :=
  ∀ U ∈ 𝓝 A.c, ∀ᶠ a in 𝓝 D.c, a ∈ equisingularValues L D →
    ∃ B : Set A.param.T, B.Finite ∧ B ⊆ U ∩ equisingularValues N A ∧ P.CoversAt a B

end StableCentralizerSlice
end

/-- Lifting on one fibre and generation on the whole filter. The rational
separation and orbit hypotheses are imposed on the centralizer only. -/
def StableSliceGenerationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}
    (P : StableCentralizerSlice D A m r) (c : M.tests.Q →ₗ[ℂ] R.tests.Q), P.Realizes c →
    (∀ a (B : Set A.param.T), B.Finite → P.CoversAt a B → stableFibreAt D m a ≤
      (supportedOn R.tests A.index B ⊓ stableDual R.tests (sourceRows R r)).map c.dualMap) ∧
    ∀ (L : SourceLevi X M) (N : SourceLevi Y R), P.CoversNear L N → RationalGermCuts N A →
      (∀ b ∈ equisingularValues N A, Nonempty (OrbitRepresentatives R.α (A.param.fibre b))) →
      let H := A.near (stableEquisingularSupport N r)
      let K := D.near (stableEquisingularSupport L m)
      K ≤ map c.dualMap H ∧
      ((∀ᶠ x in H, c.dualMap x ∈ equisingularSupport L) → map c.dualMap H = K) ∧
      ∀ {t : LocalTriplet X} (S : StableInputs t L), S.levi = m → ∀ (U : GermCentre X)
        (s : Dist M.tests →ₗ[ℂ] Dist X.tests),
        (∀ᶠ x in H, s (c.dualMap x) ∈ stableSourceOver X S.ambient (U.param.fibre U.c)) →
        StableGermValues S D U s

end Langlands.Stabilization.Ordinary.Local
