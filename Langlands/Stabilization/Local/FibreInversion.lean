import Langlands.Stabilization.Local.GeometricWeights
import Langlands.Stabilization.Local.Weighted.Endoscopic
import Langlands.Endoscopy.SimultaneousTransfer.RegularBlock

/-! # Inversion on an elliptic matching fibre in MW X.3.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.FibreInversion
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open GeometricIndices Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{0,0} F}
  (B : Z.RegularBlock)

abbrev Classes := ↥(Z.representatives B.base).reps

/-- One ambient space containing the source Levi, with a realization of
each chosen row by ordinary transfer in its weighted comparison. -/
structure Side where
  G : SourceSpace F
  t : LocalTriplet G
  L : SourceLevi G Z.X
  C : ComparisonInputs t L
  idx : ↥B.chosen → C.E.Idx
  p : ∀ j, (C.E.levi (idx j)).pair.N.rows (C.E.levi (idx j)).Y.E
  geometric : ∀ j, (C.E.levi (idx j)).Y.tests.eval (p j).val ∈ stableGeom (C.E.levi (idx j)).Y
  matchesRow : ∀ j f,
    (C.E.levi (idx j)).Y.tests.eval (p j).val
      ((C.E.levi (idx j)).transfer (Z.X.tests.classOf f)) =
        (Z.main j.val.1).rows.row j.val.2 f

namespace Side
variable {B} (P : Side B)

def source (f : P.G.tests.Q) (i : Classes B) : ℂ :=
  P.C.E.integral P.C.stable (Z.X.tests.eval i.val) f

def target (f : P.G.tests.Q) (j : ↥B.chosen) : ℂ :=
  (P.C.E.ambient (P.idx j)).individual (P.C.stable (P.idx j))
    ((P.C.E.levi (P.idx j)).Y.tests.eval (P.p j).val) f

end Side

def ratio (fin : ∀ i : Classes B, Finite (X i.val)) (i : Classes B) : ℝ :=
  letI := fin i
  x i.val (Z.X.D.model i.val)

def Recovers (fin : ∀ i : Classes B, Finite (X i.val)) : Prop :=
  ∀ (P : Side B) f i, P.source f i =
    (ratio B fin i : ℂ) * ∑ j, (B.matrix.root j)⁻¹ * (B.matrix.delta j i)⁻¹ * P.target f j

def Pairings (fin : ∀ i : Classes B, Finite (X i.val)) : Prop :=
  ∀ (P Q : Side B) (f : P.G.tests.Q) (g : Q.G.tests.Q) (t : ℝ),
  (∀ j : ↥B.chosen, dTheta (Z.main j.val.1).N = t) →
  (∀ j i, conj (B.matrix.delta j i) = (B.matrix.delta j i)⁻¹) →
  let stable := ∑ j, conj (P.target f j) * Q.target g j
  (∀ (a : TwistedSplitComponent Z.X.α)
      (d : ∀ i : Classes B, EllipticMeasure a i.val (Z.X.D.model i.val)),
    (∀ i k, fullVolume (d i) = fullVolume (d k)) →
    (∑ i, (iPrime (d i) : ℂ) * conj (P.source f i) * Q.source g i) =
      ∑ i, ((iPrime (d i) * t⁻¹ * (ratio B fin i)^2 : ℝ) : ℂ) * stable) ∧
  ((∀ i, B.matrix.index i = 1) → ∀ i,
    (∑ k, conj (P.source f k) * Q.source g k) =
      ((t⁻¹ * ratio B fin i : ℝ) : ℂ) * stable)

def Statement : Prop :=
  MatchingClasses.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{0,0} F}
    (B : Z.RegularBlock), IsConnectedReductive Z.X.G →
    ∃ fin : ∀ i : Classes B, Finite (X i.val), Recovers B fin ∧ Pairings B fin

#check Side.target
#check Recovers
#check Pairings
#check Statement

end Langlands.Stabilization.Local.FibreInversion
