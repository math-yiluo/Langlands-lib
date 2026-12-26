import Langlands.Endoscopy.CoTempered.MixedRealization
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # The tempered rows used to bound mixed induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet SmoothRep HarmonicAnalysis
open scoped Classical
universe t v k i g r o a w
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {y : Key K} (q : B.Presentation y) (d : Key K)
    {W : Type w} (M : MixedBlocks W)

/-- A choice of tempered presentations for the inducing classes. The row
index reads the entire residual parameter, including blocks of other type.
Separation is required only for the ambient parameters in this collection. -/
structure Series where
  rows : Set (TemperedBlockMultiset W)
  key : rows → Key K
  pres : ∀ j, B.Presentation (key j)
  hr : ∀ j, (B.P (pres j).residual).group = (B.P q.residual).group
  ha : ∀ j, (B.P (key j)).group = (B.P y).group
  inner : ∀ j, (pres j).residual.G.Tempered (pres j).residual.ψ
  outer : ∀ j, (key j).G.Tempered (key j).ψ
  gl : ∀ j, Finset.univ.val.map (pres j).gl = Finset.univ.val.map q.gl
  read : B.C.Block → W × ℕ+
  blocks : ∀ j, (B.P (pres j).residual).blocks.map read = j.val
  diag : ∃ j, j.val = M.diagonal ∧ (pres j).residual = d
  covers : ∀ c : q.Class, (B.group q.residual).Tempered c.val →
    ∃ j b, identify q.residual (pres j).residual (hr j)
      ((B.packet (pres j).residual).label b) = c.val
  separate : ∀ j k b b', identify y (key j) (ha j) ((B.packet (key j)).label b) =
      identify y (key k) (ha k) ((B.packet (key k)).label b') →
    (B.P (key j)).blocks = (B.P (key k)).blocks
  compare : ∀ j (c : q.Class) (b : (B.packet (pres j).residual).Occ),
    identify q.residual (pres j).residual (hr j) ((B.packet (pres j).residual).label b) = c.val →
    ∀ f f', HEq f f' → Character.distribution (B.group y).haar (R.ind q c) (R.adm q c) f =
      Character.distribution (B.group (key j)).haar
        (R.ind (pres j) ((B.packet (pres j).residual).toSupport b)) (R.adm _ _) f'

/-- The two partial parameters used by both forms of the inner induction.
Only the values on the relevant tempered rows are prescribed. -/
structure Parameters (same : (B.P d).group = (B.P q.residual).group) where
  base : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X → Option (TemperedBlockMultiset W)
  ext : IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X → Option (TemperedBlockMultiset W)
  detects₀ : ∀ π : LocalGroup.Irr.{g,r} (B.group q.residual),
    base π.val ≠ none ↔ (B.group q.residual).Tempered π
  detects : ∀ π : LocalGroup.Irr.{g,r} (B.group y), ext π.val ≠ none ↔ (B.group y).Tempered π
  diagonal : ∀ j, base (identify q.residual d same ((B.packet d).label j)).val = some M.diagonal
  tempered : MixedRealization.TemperedInduction R q M base ext
end MixedHead

/-- Obtain the two partial parameters from the tempered presentations, using
packet compatibility strictly below the ambient degree. -/
def MixedHeadTemperedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {y : Key K} {q : (L.table K).Presentation y} {d : Key K} {W : Type w} {M : MixedBlocks W}
    (_S : MixedHead.Series (L.ops K) q d M),
    L.PacketInput G → L.ComponentTemperedInput G → y.G.degree < G.degree →
    ¬ ((L.table K).group q.residual).AbelianIndexTwo → ¬ ((L.table K).group y).AbelianIndexTwo →
    d.G.Tempered d.ψ ∧ ∃ same, Nonempty (MixedHead.Parameters (L.ops K) q d M same)

#check MixedHeadTemperedStatement
end Langlands.Endoscopy.CoTempered
