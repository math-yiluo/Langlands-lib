import Langlands.Endoscopy.CoTempered.TableDerivative
import Langlands.Endoscopy.CoTempered.StarExactCounts

/-! # Jacquet coefficients on a finite-length representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
universe t v k i g r o w u

/-- The coefficient vector of an admissible finite-length representation
of a single group, zero outside its group in the ambient table. -/
structure StarConstituents {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {H : B.C.G}
    (X : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) (v : TableIrr B →₀ ℕ) : Prop where
  admissible : X.IsAdmissible
  finite : X.HasFiniteLength
  counts : ∀ b : B.S.Irr H, HasJordanHolderMultiplicity X.obj ((B.Y.group H).model b).obj
    (v (tableFiber B H b))
  outside : ∀ z : TableIrr B, z.1 ≠ H → v z = 0

/-- Extract the Jacquet coefficients of the whole representation using
its ambient vector. A nontrivial representation has a nonzero vector. -/
def StarJacquetVectorStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : B.C.G}
    (X : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) (v : TableIrr B →₀ ℕ),
    StarConstituents X v → (Nontrivial X → v ≠ 0) ∧
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W)
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (ρ : W) (d : ℕ) (H' : B.C.G) (b : B.S.Irr H'),
    match D.levi H (D.rank ρ) H' with
    | none => jac ρ d v ⟨H',b⟩ = 0
    | some P => Jacquet.Localization.IsLimitOfCompactSubgroups P.U →
        P.Multiplicity X (D.seg ρ d) ((B.Y.group H').model b) (jac ρ d v ⟨H',b⟩)

end Langlands.Endoscopy.CoTempered
