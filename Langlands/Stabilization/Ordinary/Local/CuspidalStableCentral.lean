import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Stable central deformation on a cuspidal test -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.Weighted.Expansions
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The central expansion at a stable fibre, with no stable-image condition
on the coefficients of the ambient term. -/
def cuspidalStabilityGenerators {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (P : StabilityDomain) (S : StableInputs t L)
    (B : LocalSystemB X) (D : GermCentre M) (laws : DescentLaws.{0}) : Set (Dist M.tests) :=
  {δ | δ ∈ stableSourceOver M S.levi (D.param.fibre D.c) ∧
    ∃ v : D.param.inputs S.levi D.c, v.val = δ ∧
    ∃ (A : StableCentralChart S D.param D.c laws) (H : Type) (_ : Fintype H)
      (m : H → StableMiddle P S A.I), ∀ f, ∃ g,
      Equivalent A.walls A.d (fun a => S.integral B (A.translated v a) f) g ∧
      germ F A.I g = germ F A.I (fun _ => S.integral B v.val f) + A.top v f +
        ∑ i, germ F A.I fun a => (m i).rows.integral B ((m i).coefficient a).val f}

/-- On a fixed test, pass from regular stable rows to equisingular fibres,
then to the span of central deformations for stably null tests with zero constant term. -/
def CuspidalStableCentralStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L) (B : LocalSystemB X),
    S.Equisingular B → ∀ f : X.tests.Q,
    (∀ p ∈ L.L.regular, S.integral B (stableRow M.tests (sourceRows M S.levi) p) f = 0) →
    (∀ O, EquisingularClass L true O → ∀ δ ∈ stableSourceOver M S.levi O, S.integral B δ f = 0) ∧
    ∀ (P : StabilityDomain) (laws : DescentLaws.{0}) (D : GermCentre M),
      f ∈ stableKernel X.tests (sourceRows X S.ambient) → L.constant laws f = 0 →
      LocalInductionHypotheses (StabilityAssertion P) t L →
      ∀ δ ∈ Submodule.span ℂ (cuspidalStabilityGenerators P S B D laws), S.integral B δ f = 0

end Langlands.Stabilization.Ordinary.Local
