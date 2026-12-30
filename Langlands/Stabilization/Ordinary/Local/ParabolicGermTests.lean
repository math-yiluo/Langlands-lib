import Langlands.Stabilization.Ordinary.Local.StableEllipticFibre
import Langlands.Stabilization.Ordinary.Local.ParabolicTransfer

/-! # Parabolic test restrictions and simultaneous cuspidal representatives -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Ordinary.TestRestrictions

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The part of the orbital quotient that has a cuspidal representative
as a germ at the given centre. -/
noncomputable def Germs.locallyCuspidal {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {X : SourceSpace F}
    (U : GermCentre X) : Submodule ℂ X.tests.Q :=
  vanishing X.tests (regularNear X.tests U.index {U.c}) ⊔ X.elliptic

/-- The parabolic labels defining the restricted tests in Arthur III §3,
and simultaneous interpolation on finite sets of their translates. -/
def ParabolicGermTestsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    {I : Type} [Finite I] {Y : I → SourceSpace F} (R : ∀ i, SourceLevi X (Y i)),
    X.LeviCover Y R → X.D.Coherent → ∀ (laws : RowLaws.{0}) {Z J : Type}
    (U : Z → GermCentre X) (orb : Z → J → Dist X.tests) (par : Set J),
    let W := fun z => parabolicFibre (U z) R laws.toDescentLaws
    (∀ z, Submodule.span ℂ (orb z '' par) = W z) →
    let V := fun z => vanishing X.tests (regularNear X.tests (U z).index {(U z).c})
    let K := fun S : StableSource X => stableKernel X.tests (sourceRows X S)
    localZero orb par = ⨅ z, Germs.locallyCuspidal (U z) ∧
    (∀ f ∈ localZero orb par, ∀ z,
      (∀ δ ∈ W z, δ f = 0) ∧
      ∀ S, f ∈ K S → ∀ δ ∈ W z ⊔ stableSourceOver X S ((U z).param.fibre (U z).c),
        δ f = 0) ∧
    (∀ f, f ∈ localZero orb par ↔ ∀ s : Finset Z, ∃ g ∈ X.elliptic,
      (∀ z ∈ s, f - g ∈ V z) ∧ ∀ S, f ∈ K S → g ∈ K S) ∧
    ((∀ z, Submodule.span ℂ (Set.range (orb z)) = (U z).distributions) →
      localDoubleZero orb = ⨅ z, V z)

end Langlands.Stabilization.Ordinary.Local
