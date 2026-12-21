import Langlands.Endoscopy.CoTempered.MixedHead
import Langlands.Endoscopy.CoTempered.TableSpectrum
import Langlands.Endoscopy.CoTempered.MixedEndpoint

/-! # The two tempered packets inside the mixed standard modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MixedEndpoint
open scoped Classical
universe t v k i g r o a w
namespace MixedTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
  {X Y : Key K} {D : TableLabels B W}

/-- A good tempered key with labels that distinguish distinct blocks. -/
structure Fiber (D : TableLabels B W) (X : Key K) where
  tempered : X.G.Tempered X.ψ
  good : (B.P X).bad = 0
  reads : ∀ j k, D.label X j = D.label X k → (B.P X).block j = (B.P X).block k

/-- Regard an occurrence of the given packet as an element of the spectrum. -/
def Fiber.occ (E : Fiber D X) (j : (B.packet X).Occ) : TableOcc B :=
  ⟨X,E.tempered,E.good,j⟩

/-- The standard quotient associated to a tempered label. -/
def Fiber.Head (E : Fiber D X) (F : MixedHead.Family B X Y) (π : TableOcc B) (z : TableIrr B) : Prop :=
  ∃ j, π = E.occ j ∧ z = ⟨(B.P Y).group,F.quotient j⟩

/-- Realization of the induction operator on the specified parameter. Each
constituent is recorded by the actual standard module at the given label. -/
def Fiber.Covers (E : Fiber D X) (F : MixedHead.Family B X Y)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (φ : Multiset (W × ℕ)) : Prop :=
  ∀ π, TableOcc.param D π = φ → ∀ z, I (atom (TableOcc.code π)) z ≠ 0 →
    ∃ (j : (B.packet X).Occ) (v : B.S.Irr (B.P Y).group), π = E.occ j ∧ z = ⟨(B.P Y).group,v⟩ ∧
      (F.standard j).factors v.val ≠ 0

/-- Temperance in the group indexed by the disjoint union. -/
def temp (z : TableIrr B) : Prop := (B.Y.group z.1).Tempered z.2

end MixedTable
open MixedTable

/-- Read the inner induction and its two mixed standard modules on the table.
In particular, the restriction and the value at the added generator hold
for each occurrence, including when the GL block was already present. -/
def MixedTableStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {W : Type w} (D : TableLabels B W) {x y z : Key K}
    (h : B.Presentation z) (L : h.Counts) (E : Fiber D h.residual) (U : Fiber D z)
    (F : MixedHead.Family B h.residual x) (Q : MixedHead.Family B z y)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (φ : Multiset (W × ℕ)) (b : W) (n : ℕ)
    (j : {j // B.C.goodType (B.P z).group (h.gl j)}),
    h.t = 1 → R.Realizes h L → (B.P x).group ≠ (B.P y).group →
    (∀ i, D.label z (h.keep i) = D.label h.residual i) →
    (∀ s, D.label z (h.places (.inr (j,s))) = (b,n)) →
    E.Covers F I φ → U.Covers Q I (φ + Multiset.replicate 2 (b,n)) →
    let head := fun π v => E.Head F π v ∨ U.Head Q π v
    (∀ π π' v, head π v → head π' v → π = π') ∧
    (∀ π, (TableOcc.param D π = φ ∨ TableOcc.param D π = φ + Multiset.replicate 2 (b,n)) →
      ∀ v, I (atom (TableOcc.code π)) v ≠ 0 → temp v ∨ head π v) ∧
    (∀ i, TableOcc.gen D (U.occ i) b n = B.sign z i (e (h.places (.inr (j,false))))) ∧
    ∀ a : L.Occ,
      TableOcc.param D (U.occ (L.matchOcc a)) = TableOcc.param D (E.occ a.1) +
        Multiset.replicate 2 (b,n) ∧
      ∀ c d, (c,d) ∈ TableOcc.param D (E.occ a.1) →
        TableOcc.gen D (U.occ (L.matchOcc a)) c d = TableOcc.gen D (E.occ a.1) c d

#check MixedTableStatement
end Langlands.Endoscopy.CoTempered
