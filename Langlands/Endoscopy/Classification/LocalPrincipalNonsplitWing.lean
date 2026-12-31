import Langlands.Endoscopy.Classification.LocalPrincipalNonsplitNorm
import Langlands.Endoscopy.Classical.EvenOrthogonalRationalPoints

/-! # Split coordinates for a nonsplit even orthogonal group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Quaternionic EvenOrthogonal.MatrixModel SimultaneousTransfer SelfDualBlocks
open scoped PointInstances
universe u v

local instance (m : ℕ) : Nonempty (Coord m) := ⟨mid m⟩

/-- The defining representation of the even orthogonal group on geometric
points, in the original coordinates with a binary plane. -/
def evenGeometricMatrix {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    {K : Type v} [Field K] [Algebra F K] (e : AlgebraicClosure F →ₐ[F] K) (m : ℕ) (d : Fˣ) :
    rationalPoints (geometricGroup (scheme m d)) →* GeneralLinear (SplitBC.size .sp (m+1)) K :=
  (Matrix.GeneralLinearGroup.map (e.toRingHom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure F))).hom.hom)).comp
    ((ScalarNormOnePoints.matrix (rowForm m d) (Over.mk (toAlgebraicClosure F))).comp
      (baseChangeBasePointsEquiv (toAlgebraicClosure F) (scheme m d)).toMonoidHom)

/-- For either square root of a nonsquare discriminant, the wing basis
realizes the nonsplit descent data with the two middle coordinates exchanged. -/
def NonsplitWingStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
    {K : Type v} [NormedField K] [NormedAlgebra F K] [IsAlgClosure F K] [CharZero K]
    (e : AlgebraicClosure F →ₐ[F] K) (m : ℕ) (d : Fˣ), (∀ x : F, x ^ 2 ≠ (d : F)) →
    ∀ (r : K) (hr : r ≠ 0), r ^ 2 = algebraMap F K d →
    ∃ C : NonsplitCoordinates (scheme m d) (SplitBC.size .sp (m+1)) K,
      (∀ x, C.rep x = (wingBasis m r hr)⁻¹ * evenGeometricMatrix e m d x * wingBasis m r hr) ∧
      C.change = monomial (Equiv.swap (mid m) (mid' m)) 1 ∧ C.f r = -r

end Langlands.Endoscopy.Classification.PrincipalCuts
