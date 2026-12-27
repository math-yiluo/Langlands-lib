import Langlands.Endoscopy.CoTempered.StarJacquetVector
import Langlands.Endoscopy.CoTempered.StarGeometricProjection
import Langlands.Endoscopy.CoTempered.StarJacquetAction

/-! # Projection of a Jacquet series grouped by GL factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
open scoped Classical
universe t v k i g r o w u

/-- A composition series of the normalized Jacquet module at rank `D.rank ρ`.
Block `j` has GL representation `Z j` and residual classes counted by `v j`.
The same GL representation may occur in several blocks. -/
def TableJacquetData.Expansion {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W) {H : B.C.G}
    (X : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) {ι : Type}
    (Z : ι → SmoothRep.{0,u,r} ℂ (GeneralLinear (D.rank ρ) E)) (v : ι → TableIrr B →₀ ℕ) : Prop :=
  (∀ j, (Z j).IsIrreducible) ∧
    (((∀ M, D.levi H (D.rank ρ) M = none) ∧ ∀ j, v j = 0) ∨
      ∃ M P, D.levi H (D.rank ρ) M = some P ∧ Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
        ∃ (n : ι → ℕ) (q : ∀ j, Fin (n j) → B.S.Irr M),
          (∀ j, v j = ∑ l, Finsupp.single (tableFiber B M (q j l)) 1) ∧
          ListsFactors (jacquet P X).obj (fun s : Σ j, Fin (n j) =>
            Rep.of (tensor P (Z s.1) ((B.Y.group M).model (q s.1 s.2)))))

/-- An actual operator selects the blocks with the prescribed GL factor. -/
def StarJacquetExpansionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ),
    D.Tower → (D.seg ρ d).IsIrreducible →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ {H : B.C.G} (X : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) (x : TableIrr B →₀ ℕ),
    StarConstituents X x → ∀ {ι : Type} [Fintype ι]
      (Z : ι → SmoothRep.{0,u,r} ℂ (GeneralLinear (D.rank ρ) E)) (v : ι → TableIrr B →₀ ℕ),
    D.Expansion ρ X Z v → jac ρ d x =
      ∑ j, if Nonempty ((Z j).representation.Equiv (D.seg ρ d).representation) then v j else 0

end Langlands.Endoscopy.CoTempered
