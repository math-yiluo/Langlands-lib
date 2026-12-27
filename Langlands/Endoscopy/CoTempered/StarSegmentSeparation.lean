import Langlands.Endoscopy.CoTempered.TableJacquet

/-! # Distinct real exponents of attached GL factors -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
universe t v k i g r o w u

/-- At positive rank the segment label is determined by the isomorphism
class, even without uniqueness of the unitarizable model in `SegAttached`. -/
def StarSegmentSeparationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W)
      (attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ → ∀ d e : ℕ,
    Nonempty ((D.seg ρ d).representation.Equiv (D.seg ρ e).representation) ↔ d = e

end Langlands.Endoscopy.CoTempered
