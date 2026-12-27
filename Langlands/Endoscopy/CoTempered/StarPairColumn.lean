import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.CoTempered.StarOddRestriction

/-! # Restricting a realized tempered induction to the original generators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp
open scoped Classical
universe t v k i g r o a w

namespace StarPairColumn
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} {M : TableLabels B W}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

/-- An induction on a residual packet with known block positions and
multiplicities given by the summands of the realized presentation. -/
structure Column (O : J.Operators) (M : TableLabels B W) (A : Module.End ℕ (TableIrr B →₀ ℕ))
    (extra : Multiset (W × ℕ)) (x : Key K) where
  p : B.Presentation x
  src : MixedTable.Fiber M p.residual
  tgt : MixedTable.Fiber M x
  keep : ∀ j, M.label x (p.keep j) = M.label p.residual j
  insert : Finset.univ.val.map (fun z => M.label x (p.places (.inr z))) = extra
  N : p.Counts
  realizes : O.Realizes p N
  count : ∀ j q, A (single (src.occ j).code 1) q =
    Fintype.card {s : N.Summand ((B.packet p.residual).label j) //
      (⟨(B.P x).group, N.label _ s⟩ : TableIrr B) = q}

/-- Keys retained in the family spectrum based at `σ`. -/
def InFamily (σ : TableOcc B) (x : Key K) : Prop :=
  σ.key.G.SameFamily x.G ∧ σ.key.G.degree % 2 = x.G.degree % 2

end StarPairColumn
open StarPairColumn

/-- Columns of a realized induction satisfy restriction and multiplicity one
on the family. Every member of the target packet comes from such a column. -/
def StarPairColumnStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W] (M : TableLabels B W)
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (O : J.Operators)
    (code : Function.Injective (TableOcc.code (B := B)))
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (σ : TableOcc B),
    let X := starFamilySpectrum M code jac σ
    ∀ (A : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ)) (x : Key K)
      (C : Column O M A extra x),
    (∀ (h : InFamily σ C.p.residual) j,
      PairRestriction X.system X.code ⟨C.src.occ j,h⟩ A extra ∧
      ∀ q, A (single (C.src.occ j).code 1) q ≤ 1) ∧
    (∀ (_h : InFamily σ x) k, ∃ r : X.Rep, X.param (⟨C.tgt.occ k,_h⟩ : X.Rep) =
      X.param r + extra ∧ single (C.tgt.occ k).code 1 ≤ A (single (X.code r) 1))

end Langlands.Endoscopy.CoTempered
