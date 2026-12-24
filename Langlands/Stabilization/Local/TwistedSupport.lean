import Langlands.Stabilization.Local.TwistedExceptional
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport

/-! # Semisimple parameters for the twisted local map -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
  {Y : Type z} [TopologicalSpace Y]

def semisimpleFibre (P : OrbitParameter M.α Y) (y : Y) : Set (rationalPoints M.G) :=
  {s | TwistedSemisimple M.α s ∧ P.value s = y}

/-- Class map, Jordan decomposition, representatives on each fibre, and
the factorization of the twisted height through the class map. -/
structure Coordinates (M : SourceSpace F) (Y : Type z) [TopologicalSpace Y] where
  P : OrbitParameter M.α Y
  jordan : JordanParameter M.α P.value
  reps : ∀ y, OrbitRepresentatives M.α (semisimpleFibre (M := M) P y)
  height : Y → HeightImage M.α
  loc : IsLocallyConstant height
  factor : ∀ x, (twistedHeight M.α).height x = height (P.value x)

def Coordinates.index (A : Coordinates M Y) (i : Regular M.α) : Y := A.P.value i.val

/-- The almost compact patching parameters of the normalized source. -/
def Coordinates.param (A : Coordinates M Y) : Epsilon.Parameters (chart M) A.index where
  invariant := A.P.value
  continuous := A.P.continuous
  height := A.height
  loc := A.loc
  factor i := A.factor i.val
  fibre i f g hf := by
    have he : weightedOrbit (rationalTwist M.α) i.val (M.D.le i) M.D.ω f =
        weightedOrbit (rationalTwist M.α) i.val (M.D.le i) M.D.ω g := by
      unfold weightedOrbit
      split
      · funext q
        induction q using Quotient.inductionOn with
        | _ x => exact congrArg ((M.D.ω x : ℂ) * ·) (hf _ (A.P.invariant x i.val))
      · rfl
    change M.D.normalized M.d i f = M.D.normalized M.d i g
    simp only [Source.normalized, LinearMap.smul_apply, integrateForms, weightedRestriction,
      LinearMap.coe_mk, AddHom.coe_mk, he]

def TwistedSupportStatement : Prop :=
  Epsilon.ExceptionalStatement.{0,0,z} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T2Space Y]
    (A : Coordinates M Y),
    sourceGeom M = supportedOn M.tests A.index Set.univ ∧
    (∀ y, sourceOver M (semisimpleFibre (M := M) A.P y) =
      supportedOn M.tests A.index {y}) ∧
    ∀ (t : LocalTriplet M) (f : M.tests.Q),
      f ∈ tests t A.P.value ↔
        ∀ y ∈ exceptional t A.P.value,
          ∀ δ ∈ sourceOver M (semisimpleFibre (M := M) A.P y), δ f = 0

end Langlands.Stabilization.Local.Twisted
