import Langlands.Endoscopy.CoTempered.MixedSelect
import Langlands.Endoscopy.CoTempered.MixedTailFamily
import Langlands.Endoscopy.CoTempered.TableSeparation
import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # Derivative families and the support of a mixed standard induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k f
namespace MixedTableScope
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {x y : Key K}

/-- The family and standard degree parity retained by a classical Levi. -/
def Within {Q : Type t} (G H : Index Q) : Prop :=
  G.SameFamily H ∧ G.degree % 2 = H.degree % 2

/-- Compare induction of the actual label to the standard character on the target group. -/
def Agrees (E : MixedTable.Fiber T.L x) (F : MixedHead.Family B x y)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ j, (I (atom (E.occ j).code)).mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero =
    Finsupp.embDomain (tableFiber B (B.P y).group) (F.character ((B.packet x).label j))

/-- A statement about one family, including base identification and the two
support implications used for selection and for the marked comparison. -/
structure Reads (A : MixedTail.Scope T.spectrum) : Prop where
  fiber : ∀ {x : Key K} (E : MixedTable.Fiber T.L x) (j : (B.packet x).Occ),
    A.mem (E.occ j) → ∀ τ : TableOcc B, A.mem τ → τ.param T.L = (E.occ j).param T.L →
      ∃ i, τ = E.occ i
  factors : ∀ {x y : Key K} (E : MixedTable.Fiber T.L x) (F : MixedHead.Family B x y) I,
    Agrees (T := T) E F I → ∀ j (π : B.S.Irr (B.P y).group),
    (F.standard j).factors π.val ≠ 0 → I (atom (E.occ j).code) ⟨(B.P y).group,π⟩ ≠ 0
  covers : ∀ {x y : Key K} (E : MixedTable.Fiber T.L x) (F : MixedHead.Family B x y) I,
    Agrees (T := T) E F I → ∀ j, A.mem (E.occ j) →
    (∀ (τ : TableOcc B) z, I (atom τ.code) z ≠ 0 → A.mem τ) →
    E.Covers F I ((E.occ j).param T.L)

end MixedTableScope
open MixedTableScope

/-- Realize the family on a Jacquet table using the actual Levi support.
Within this family the block labels identify the packet, including in degree zero. -/
def MixedTableScopeStatement : Prop :=
  TableSeparationStatement.{u,g,r,i,o,w,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) {E : Type f} [Field E] [TopologicalSpace E]
    (D : TableJacquetData.{t,v,k,i,g,r,o,w,f} B E W) (G : Index (Quadratic V)),
    D.Actual T.jac → (∀ H m H', D.levi H m H' ≠ none → Within (B.index H) (B.index H')) →
    ∀ {F : StarFactors.{u}} (base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F)
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)),
    BlockTraceCatalog B → (∀ x, B.Presents x) →
    (∀ x : TableOcc B, ∃ e : StarCoordinates F x.key.G base,
      Nonempty (TemperedBlockLabels T.L basis x.key e)) →
    ∃ A : MixedTail.Scope T.spectrum, (∀ x : TableOcc B, A.mem x ↔ Within G x.key.G) ∧
      Reads (T := T) A

#check MixedTableScopeStatement
end Langlands.Endoscopy.CoTempered
