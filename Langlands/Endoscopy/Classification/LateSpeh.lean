import Langlands.Endoscopy.Classification.LateStages
import Langlands.Representation.Classification.TadicUnitaryStatement

/-! # General linear blocks for proper induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification GeneralLinear

universe u v w i g r o f h

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- Realize the assigned GL model as the irreducible quotient of a centred
string over the coefficient field. The square-integrable datum need not be
supplied with a form. -/
def GeneralLinear.SpehQuotient (T : B.GeneralLinear) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{f} p) (b : B.C.Block) : Prop :=
  let A := F.canonicalTopologicalData
  letI := A.topology
  let H := T.group (B.C.dim b)
  ∃ (d : SpehDatum.{f,h} F A) (π : SmoothRep.{0,f,max f h} ℂ
      (Langlands.GeneralLinear d.degree F.Carrier))
      (e : H.X ≃ₜ* Langlands.GeneralLinear d.degree F.Carrier),
    d.rank = B.C.lDim b ∧ d.length = B.C.arthurDim b ∧
    d.delta.IsIrreducible ∧ A.IsSquareIntegrable d.delta.representation ∧
    IsIrreducibleQuotient d.centeredInduced.representation π.representation ∧
    Nonempty (Representation.Equiv (H.model (T.rep b)).representation
      (π.representation.comp e.toMulEquiv.toMonoidHom))

/-- Only GL blocks appearing in proper presentations are needed. The degree
bound is recorded on the input side. -/
def GeneralLinear.ProperSpeh (T : B.GeneralLinear) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{f} p) (x : Key K) : Prop :=
  ∀ (q : B.ProperInduction x) (l : Fin q.t), B.C.dim (q.gl l) < x.G.degree →
    T.SpehQuotient.{u,v,w,i,g,r,o,f,h} F (q.gl l)

end PacketTable

/-- Supply the GL positivity condition in the proper case from square-integrable
representations and quotient identities. -/
def LateSpehStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (T : B.GeneralLinear)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p),
    (∀ b, T.SpehQuotient.{u,v,w,i,g,r,o,f,h} F b →
      (T.group (B.C.dim b)).Unitary (T.rep b)) ∧
    (∀ x, T.ProperSpeh.{u,v,w,i,g,r,o,f,h} F x →
      (∃ (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi T)),
        P.Normalized (B.group x) ∧ ∃ d : q.Decomposition T P, d.Assigned) →
      B.PositiveInduction T x)

end Langlands.Endoscopy.Classification
