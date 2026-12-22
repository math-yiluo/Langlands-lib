import Langlands.Endoscopy.CoTempered.InitialMovement
import Langlands.Endoscopy.CoTempered.TableJacquet
import Langlands.Endoscopy.Classification.LocalAubertCuspidal
import Langlands.Endoscopy.Classification.LocalAubertTerminal

/-! # Fixed labels at the discrete end of the initial reduction -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR HarmonicAnalysis
open SmoothRep Aubert.General Aubert.Twisted
open scoped Classical CategoryTheory.MonObj

universe u g r t v k i o w a

namespace InitialFixed
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}}

/-- A nonzero proper Jacquet module on rational points gives a maximal
parabolic occurrence on the original group. -/
def First (D : LocalGroup.RationalChart F) (e : D.X ≃ₜ* L.X)
    (π : L.Irr.{g,max (u+1) r}) (occurs : ℝ → Prop) : Prop :=
  let C := D.system.{u,r} (D.pointMeasure e)
  ∀ I : Finset D.Roots, I ≠ Finset.univ →
    ¬ Subsingleton ((jacquetFunctor (C.h I) (C.closed I)).obj
      (SmoothRep.pullback e (L.model π))) → ∃ x, occurs x

/-- Inputs for the full group once all maximal occurrences have been excluded.
In the single-label case no component comparison is required. -/
def Full (M : L.AubertModels.{g,r}) (π : L.Irr.{g,r}) : Prop :=
  Subsingleton L.Irr.{g,r} ∨
  (Nonempty (IndexTwo L.identity.toSubgroup) ∧ M.Computes π ∧
    (∃ P : Representation.IntertwiningMap
      ((M.sharp π).representation.comp L.identity.toSubgroup.subtype)
      ((L.model π).representation.comp L.identity.toSubgroup.subtype), P ≠ 0) ∧
    (Even (M.rank π) ∨ ¬ Representation.IsIrreducible
      ((L.model π).representation.comp L.identity.toSubgroup.subtype)) ∧
    ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) → M.outer π f = L.theta π f)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (u+1) r,o} K} {W : Type w} [DecidableEq W]

/-- Maximal Jacquet tests for the actual tempered representative and their
relation to the model used in the packet assignment. -/
def Inputs (O : B.Operators.{t,v,k,i,g,r,o,u} F) (T : JacquetTable B W) (σ : TableOcc B) : Prop :=
  let L := B.Y.group σ.code.1
  letI := LocalGroup.isNonarchimedean L
  ∃ (E : Type a) (_ : Field E) (_ : TopologicalSpace E)
    (C : ClassicalParabolics E L.X) (T₀ : LocalFieldData E)
    (attached : W → ∀ l, SmoothRep.{0,a,max (u+1) r} ℂ (GeneralLinear l E) → Prop),
    Nonempty (T.spectrum.Tests.{g,max (u+1) r,w,max o t,max (r+1) (u+2) g v,i,o,max g (r+1) (u+2),a}
      σ C T₀ attached (L.model σ.code.2)) ∧
    let occurs := C.OccursTwist T₀ (L.model σ.code.2) (fun _ _ => True)
    (∀ h : B.C.kind σ.code.1 ≠ .evenO,
      First.{u,g,r} (O.chart σ.code.1 h) (O.equiv σ.code.1 h) σ.code.2 occurs) ∧
    (∀ h : B.C.kind σ.code.1 = .evenO, (∀ x, ¬ occurs x) → Full (O.full σ.code.1 h) σ.code.2)

end InitialFixed

/-- The discrete labels are fixed by the permutation from tempered to dual labels. -/
def InitialFixedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{t,v,k,i,g,max (u+1) r,o} K} {W : Type w} [DecidableEq W]
    (O : B.Operators.{t,v,k,i,g,r,o,u} F) (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B)),
    JacquetHead.Action (B.duality O.models) U →
    (∀ σ : TableOcc B, InitialDiscrete T.system σ → InitialFixed.Inputs.{u,g,r,t,v,k,i,o,w,a} O T σ) →
    ∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code

end Langlands.Endoscopy.CoTempered
