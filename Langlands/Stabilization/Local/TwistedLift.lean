import Langlands.Stabilization.Local.TwistedExterior
import Langlands.Endoscopy.GeometricTransfer.Transpose

/-! # Localizing a geometric lift through the Levi transfers -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {T : Type z} [TopologicalSpace T]

/-- The Levi transfers commute with cutting in a common parameter. On each
target the parameter downstairs is invariant on all rational orbits. -/
structure LeviParameters (E : LeviTransfers L) (P : OrbitParameter M.α T) where
  target : ∀ i, StableParameter (E.levi i).Y.E T
  invariant : ∀ i g y, (target i).value ((rationalTwist (E.levi i).Y.θ).conj g y) =
    (target i).value y
  respects : ∀ i, (sourceTests M.d P).Respects (stableTests (E.levi i).Y.s (target i))
    (E.levi i).entry.transfer

def TwistedLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L)
    {T : Type z} [TopologicalSpace T] [ZeroDimensionalSpace T] [T2Space T]
    (P : OrbitParameter M.α T) (Q : LeviParameters E P),
    (∀ S : Set T, S.Finite → ∀ δ ∈ sourceGeom M,
      δ ∈ (sourceTests M.d P).supported S →
      ∃ d : E.inputs, E.transfer d = δ ∧
        ∀ i, StableSupport (E.levi i).Y (d i) ((Q.target i).value ⁻¹' S)) ∧
    ∀ p : L.L.regular, ∃ d : E.inputs, E.transfer d = M.tests.eval p.val ∧
      ∀ i, StableSupport (E.levi i).Y (d i) ((Q.target i).value ⁻¹' {P.value p.val.val})

end Langlands.Stabilization.Local.Twisted
