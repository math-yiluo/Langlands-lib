import Langlands.Endoscopy.Transfer.ExponentialOrbital
import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Langlands.Endoscopy.LieTrace.Transfer

/-! # Ordinary transfer at the identity from Lie algebra transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
attribute [local instance] actualDescentLieTop
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {ψ : UnitaryAdditiveCharacter F} (A : LocalMatching X Y)
  (D : LieKernel.OrdinaryData X.G Y.H) (P : LieKernel.Kernel X.G ψ)
  (Q : LieKernel.Kernel Y.H ψ) (L : Chart X.α) (M : Chart Y.θ) (B : Lift Y.S M)

/-- Corresponding group and Lie transversals over a single row. -/
structure Row (p : Descent.Rows A) where
  y : M.U
  ambient : y.val ∈ D.rows
  proj : (M.exp y).val = Y.E.project p.val.val
  R : LieKernel.Orbits X.G {x | D.image y.val x}
  T : LieKernel.Orbits Y.H (LieKernel.stable Y.H (AlgebraicClosure F) y.val)
  src : Fin R.n ≃ ↥(A.reps p).reps
  tgt : Fin T.n ≃ ↥(Y.S.representatives p.val).reps
  src_mem : ∀ i, R.point i ∈ L.U
  src_exp : ∀ i, (L.exp ⟨R.point i, src_mem i⟩).val = (src i).val.val
  src_reg : ∀ i, LieKernel.Regular X.G (R.point i)
  src_measure : ∀ i, HEq (X.D.full (src i).val).ν (P.measures (R.point i) (src_reg i)).ν
  src_det : ∀ i, lieDiscriminantFactor F (R.point i) ≠ 0
  tgt_mem : ∀ j, T.point j ∈ M.U
  tgt_exp : ∀ j, (M.exp ⟨T.point j, tgt_mem j⟩).val = Y.E.project (tgt j).val.val
  tgt_lift : ∀ j, (tgt j).val.val ∈ B.W
  tgt_reg : ∀ j, LieKernel.Regular Y.H (T.point j)
  tgt_full : ∀ j, neutralPoints (Y.S.projection (tgt j).val).i =
    (rationalTwist Y.θ).centralizer (Y.E.project (tgt j).val.val)
  tgt_measure : ∀ j, HEq (Y.S.measures (tgt j).val).ν (Q.measures (T.point j) (tgt_reg j)).ν
  tgt_det : ∀ j, lieDiscriminantFactor F (T.point j) = lieDiscriminantFactor F y.val
  nonzero : lieDiscriminantFactor F y.val ≠ 0

/-- The open neighborhood is independent of the tests. -/
structure Neighborhood where
  trivial : X.D.ω = 1
  V : Set (rationalPoints Y.J)
  near : V ∈ 𝓝 1
  inside : V ⊆ B.W
  row : ∀ p : Descent.Rows A, p.val.val ∈ V → Row A D P Q L M B p

namespace Neighborhood
variable {A D P Q L M B} (C : Neighborhood A D P Q L M B)

abbrev Index := {p : Descent.Rows A // p.val.val ∈ C.V}

abbrev data (p : C.Index) := C.row p.val p.property

/-- The unnormalized group coefficient, including the twist multiplier. -/
def group (p : C.Index) (i : Fin (C.data p).R.n) : ℂ :=
  rawFactor A.A p.val.val ((C.data p).src i).val

/-- The Lie coefficient including the fourth term. -/
def lie (p : C.Index) (i : Fin (C.data p).R.n) : ℂ :=
  D.Δ (C.data p).y.val ((C.data p).R.point i) *
    (lieDiscriminantFactor F ((C.data p).R.point i) : ℂ) /
    (lieDiscriminantFactor F (C.data p).y.val : ℂ)

/-- Compare any two matching pairs, allowing different rows and no base point. -/
def Relative : Prop :=
  ∀ (p q : C.Index) (i : Fin (C.data p).R.n) (j : Fin (C.data q).R.n),
    C.group p i * C.lie q j = C.group q j * C.lie p i

end Neighborhood
end

/-- Construct ordinary matching at the identity from normalized Lie transfer and
the relative factor comparison in exponential coordinates. -/
def ExponentialTransferStatement : Prop :=
  ExponentialOrbitalStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    {ψ : UnitaryAdditiveCharacter F} (A : LocalMatching X Y)
    (D : LieKernel.OrdinaryData X.G Y.H) (P : LieKernel.Kernel X.G ψ)
    (Q : LieKernel.Kernel Y.H ψ) (L : Chart X.α) (M : Chart Y.θ) (B : Lift Y.S M)
    (C : Neighborhood A D P Q L M B), C.Relative →
    LieTrace.OrdinaryTransfer (AlgebraicClosure F) D P Q → Descent.AtIdentity A

end Langlands.Endoscopy.Transfer.Exponential
