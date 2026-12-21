import Langlands.Endoscopy.CoTempered.JacquetHead
import Langlands.Endoscopy.CoTempered.JacquetAmbient
import Langlands.Endoscopy.CoTempered.StarPacketB
import Langlands.Endoscopy.ECR.AubertDerivative

/-! # Negative Jacquet strings on inducing members and marked summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe u g r i o w t v k a l h

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

/-- The inducing label as a class in the table. -/
def StarPacketCase.inducingClass : TableIrr B :=
  ⟨(B.P c.pres.residual).group, (B.packet c.pres.residual).label c.y.1⟩

/-- The marked summand as a class in the same table. -/
def StarPacketCase.ambientClass : TableIrr B :=
  ⟨(B.P c.key).group, c.N.label _ c.y.2⟩

/-- Negative Jacquet operators on the line of the removal and the
permutation taking these classes to their tempered duals. -/
structure JacquetRun (T : JacquetTable B W) (ρ : W) where
  N : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  U : Equiv.Perm (TableIrr B)
  commute : ∀ d, 2 ≤ d → ECR.AubertDerivative U (N d) (T.jac ρ d)

namespace JacquetRun
variable {T : JacquetTable B W} {ρ : W} (L : JacquetRun T ρ)

/-- Undivided powers, with order `m` at `d` and order one at each of
the next `k` lengths of this parity. -/
def string (d m : ℕ) : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  | 0 => L.N d ^ m
  | k+1 => L.N (d + 2*(k+1)) * string d m k

/-- Exact multiplicity on the inducing members and detection by one
constituent on the ambient inductions, for each of the two orders. -/
def Transport (c b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L) (L : JacquetRun T C.ρ) : Prop :=
    let k := (C.t - C.d) / 2
    (C.CaseA →
      (T.system.ascend C.ρ C.d D.occ k = some E.occ →
        L.string C.d C.m k (Finsupp.single c.inducingClass 1) =
          Finsupp.single b.inducingClass C.m.factorial) ∧
      ∀ (A : JacquetAmbient c T D) (A' : JacquetAmbient b T E),
        A.Laws → c.X.block ≠ C.ρ →
        L.string C.d C.m k (Finsupp.single c.ambientClass 1) b.ambientClass ≠ 0 →
        ∀ τ, T.system.ascend C.ρ C.d (A.dual c.y.2) k = some τ → τ = A'.dual b.y.2) ∧
    (C.CaseB → T.Previous →
      (T.spectrum.prev C.ρ C.d D.occ = some E.occ →
        (L.N C.d ^ (C.m-1)) (Finsupp.single c.inducingClass 1) =
          Finsupp.single b.inducingClass (C.m-1).factorial) ∧
      ∀ (A : JacquetAmbient c T D) (A' : JacquetAmbient b T E),
        A.Laws → c.X.block ≠ C.ρ →
        (L.N C.d ^ (C.m-1)) (Finsupp.single c.ambientClass 1) b.ambientClass ≠ 0 →
        T.spectrum.prev C.ρ C.d (A.dual c.y.2) = some (A'.dual b.y.2))

end JacquetRun

/-- Read the inducing derivative on the negative side, and identify the
ambient derivative from one constituent when the GL line is different.
The second case uses the power of order `m-1` only. -/
def JacquetRunStatement : Prop :=
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  JacquetOddRuleStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L)
    (L : JacquetRun T C.ρ),
    JacquetHead.Action D.dual L.U → JacquetHead.Action E.dual L.U →
    L.Transport c b C D E

end Langlands.Endoscopy.CoTempered
