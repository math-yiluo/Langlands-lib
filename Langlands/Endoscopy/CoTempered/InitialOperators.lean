import Langlands.Endoscopy.CoTempered.InitialColumnClass
import Langlands.Endoscopy.CoTempered.InitialFixed
import Langlands.Endoscopy.CoTempered.InitialReconstruction

/-! # Aubert calculations on active induction columns -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup Aubert.General Aubert.Twisted
open scoped Classical CategoryTheory.MonObj

universe f j g r t v k i o w u a h l p
set_option maxHeartbeats 2500000

namespace InitialColumn
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{t,v,k,i,g,max g (max (f+1) j r),o} K}

/-- Model comparisons on the literal normalized induction. In the full
orthogonal case select a constituent by a positive Jordan–Hölder count. -/
def Geometry (C : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max j g r,o,f} F)
    (H : B.C.G) (X : SmoothRep.{0,g,max (f+1) j g r} ℂ (B.Y.group H).X) : Prop :=
  X.IsAdmissible ∧ ∀ len : X.HasFiniteLength,
    (∀ e : B.C.kind H ≠ .evenO, Cuspidal.{f,g,max j g r} (O.chart H e) (O.equiv H e)
      (FiniteLengthGrothendieckGroup.pullback (O.equiv H e) (ofRepresentation X len))) ∧
    (∀ e : B.C.kind H = .evenO, ∃ (D : IndexTwo (B.Y.group H).identity.toSubgroup) (π : B.S.Irr H),
      (∃ n, 0 < n ∧ HasJordanHolderMultiplicity X.obj ((B.Y.group H).model π).obj n) ∧
      (Nonempty (Signed.{j,g,max (f+1) r} (C H) (B.Y.group H) D (O.full H e) π
        (ofRepresentation X len)) ∨
        ∃ τ, InitialComponent.Plane (B.Y.group H) (O.full H e) π τ))

end InitialColumn

/-- Discrete fixedness and isolated movement on the degree cut, with
operator comparisons on the actual representations. -/
def InitialOperatorsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{t,v,k,i,g,max g (max (f+1) j r),o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    (C : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max j g r,o,f} F)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B)) (Q : InitialTower.System.{t,v,k,i,g,max (f+1) j r,o,w,u} J),
    JacquetHead.Action (B.duality O.models) U →
    (∀ σ : TableOcc B, InitialDiscrete T.system σ →
      InitialFixed.Inputs.{f,g,max j g r,t,v,k,i,o,w,a} O T σ) →
    (∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ) →
    (∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code) ∧
    ∀ b, InitialCut.Line.{w,t,v,k,i,g,max (f+1) j r,o,h,l,p} T b (InitialTower.data Q b) →
    TableJacquetData.ActualInduction.{t,v,k,i,g,max (f+1) j r,o,w,u} J b 1 (Q.A b) →
    (∀ σ : TableOcc B, InitialDiscrete T.system σ → (∀ d, (b,d) ∉ σ.param T.L) →
      Q.useAt b (B.index σ.code.1) → (B.index σ.code.1).degree + 2 * J.rank b ≤ Q.cap →
      ∀ H (P : TableLevi B E H σ.code.1 (J.rank b)), J.levi H (J.rank b) σ.code.1 = some P →
        InitialColumn.Geometry.{f,j,g,r,t,v,k,i,o} C O H (TableLevi.induced.{t,v,k,i,g,max (f+1) j r,o,u} P (J.seg b 1) σ.code.2)) →
    InitialMovement T.system T.spectrum.code U.symm b (InitialReconstruction.kept Q b)

end Langlands.Endoscopy.CoTempered
