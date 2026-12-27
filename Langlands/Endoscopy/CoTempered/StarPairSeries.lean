import Langlands.Endoscopy.CoTempered.StarJacquetExpansion
import Langlands.Endoscopy.CoTempered.StarSegmentSeparation
import Langlands.Endoscopy.ECR.PairDerivative

/-! # The two endpoint contributions to a derivative of segment induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear
open scoped Classical
universe t v k i g r o w u

namespace TableJacquetData
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W)

/-- Column of an operator at an ambient irreducible class. -/
def column (A : Module.End ℕ (TableIrr B →₀ ℕ)) (b : TableIrr B) := A (Finsupp.single b 1)

/-- An unprojected series at the cuspidal rank. The two outer blocks
have indices `p,q`. Each block in the Jacquet module of the input contributes
its GL factor unchanged, with the residual vector acted on by `A`. -/
def EndSeries (ρ : W) (l p q : ℕ) (A : Module.End ℕ (TableIrr B →₀ ℕ))
    (U Z : TableIrr B → TableIrr B →₀ ℕ) : Prop :=
  ∃ S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ * l) E), S.IsIrreducible ∧
    ∀ (H : B.C.G) (b : B.S.Irr H), ∃ G L, D.levi G (D.rank ρ * l) H = some L ∧
      Continuous L.decomp.projection ∧ StarConstituents (L.induced S b) (column A ⟨H,b⟩) ∧
      ∃ (m : ℕ) (Y : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
        (v : Fin m → TableIrr B →₀ ℕ),
        D.Expansion ρ ((B.Y.group H).model b) Y v ∧
        D.Expansion ρ (L.induced S b)
          (Option.elim · (D.seg ρ p) (fun y => Option.elim y (D.seg ρ q) Y))
          (Option.elim · (U ⟨H,b⟩) (fun y => Option.elim y (Z ⟨H,b⟩) (fun j => A (v j))))

/-- The full centered segment, its two single deletions and its interior.
At length two the interior is empty. The other endpoint columns of the
shortened segments are left free. -/
def PairSeries (ρ : W) (d : ℕ) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  D.EndSeries ρ d d d A (column U) (column Z) ∧
  (∃ u, D.EndSeries ρ (d-1) (d-2) d U u (column I)) ∧
  (∃ z, D.EndSeries ρ (d-1) d (d-2) Z (column I) z) ∧
  (if d = 2 then I = LinearMap.id else ∃ u z, D.EndSeries ρ (d-2) (d-2) (d-2) I u z)

end TableJacquetData

/-- Deduce the four one-cuspidal projection rules and nonzero interior
columns from composition series for normalized induction. -/
def StarPairSeriesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (attached : W → ∀ n, SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ → 2 ≤ d → D.Tower →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)), D.PairSeries ρ d A U Z I →
    PairDerivative (jac ρ d) A U Z I ∧ ∀ b, I (Finsupp.single b 1) ≠ 0

end Langlands.Endoscopy.CoTempered
