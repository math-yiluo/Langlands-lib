import Langlands.Endoscopy.CoTempered.JacquetRank
import Langlands.Endoscopy.CoTempered.JacquetSwap
import Langlands.Endoscopy.CoTempered.JacquetBlocks

/-! # From a tempered Jacquet occurrence to a residual inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k h a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
  {W : Type w} {L : TableLabels B W}

/-- A tempered occurrence, its assigned Aubert row at the smaller inducing key,
and the correspondence of individual blocks in that row. -/
structure JacquetTarget (q : B.Presentation y) (L : TableLabels B W) where
  I : InfinitesimalData.{t,v,k,h} B.C
  row : B.AubertRow I q.residual
  dual : B.Duality
  assigned : row.Assigned dual
  good : (B.P row.swap.original).bad = 0
  c : (B.packet row.swap.original).Occ
  index : (B.P q.residual).I ≃ (B.P row.swap.original).I
  length : ∀ j, (L.label row.swap.original (index j)).2 = B.C.arthurDim ((B.P q.residual).block j)
  generator : ∀ j, row.swap.quotient ((B.P q.residual).family.centralRelations.mkQ (e j)) =
    (B.P row.swap.original).family.centralRelations.mkQ (e (index j))
  basis : W ↪ I.Class
  fixed : ∀ j, I.dual (basis (L.label row.swap.original (index j)).1) =
    basis (L.label row.swap.original (index j)).1
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P q.residual).block j)) →
    (row.weights j).middle = {basis (L.label row.swap.original (index j)).1}

namespace JacquetTarget
variable (A : JacquetTarget.{g,r,i,o,w,t,v,k,h} q L)

/-- The output of the derivative on the tempered side. -/
abbrev occ : TableOcc B := ⟨A.row.swap.original,A.row.swap.tempered,A.good,A.c⟩

/-- Its assigned co-tempered inducing occurrence. -/
abbrev inducing : (B.packet q.residual).Occ := A.assigned.choose A.c

abbrev label (j : (B.P q.residual).I) : W := (L.label A.row.swap.original (A.index j)).1

theorem param : TableOcc.param L A.occ =
    ofFamily A.label (fun j => B.C.arthurDim ((B.P q.residual).block j)) := by
  unfold TableOcc.param ofFamily
  rw [← Multiset.map_univ_val_equiv A.index, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => Prod.ext rfl (A.length j)

variable {X : StarCaseData.{u,g,r,i,o,w} W} {U : StarKeyData X.D B q}

/-- Assemble the comparison from the row and the computed labels. -/
def swap (E : StarCaseRealization X U) (labels : E.label = A.label) :
    JacquetSwap.{u,g,r,i,o,w,t,v,k,h} E L where
  I := A.I
  row := A.row
  dual := A.dual
  assigned := A.assigned
  good := A.good
  index := A.index
  label := by intro j; rw [labels]; exact Prod.ext rfl (A.length j)
  generator := A.generator
  basis := A.basis
  fixed := by rw [labels]; exact A.fixed
  middle := by rw [labels]; exact A.middle

theorem swap_occ (E : StarCaseRealization X U) (labels : E.label = A.label)
    (member : U.inducingOcc = A.inducing) : (A.swap E labels).occ = A.occ := by
  change (⟨A.row.swap.original,A.row.swap.tempered,A.good,A.assigned.choose.symm U.inducingOcc⟩ :
    TableOcc B) = A.occ
  rw [member]
  exact congrArg (fun j => (⟨A.row.swap.original,A.row.swap.tempered,A.good,j⟩ : TableOcc B))
    (A.assigned.choose.symm_apply_apply A.c)

end JacquetTarget

/-- Transfer a choice of Weil names along equality of factor data. -/
def StarFactors.transportNames {F F' : StarFactors.{u}} (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) :
    W ↪ IrreducibleBasis.{u,0} (weilSubgroup F'.F F'.E) := e.symm ▸ b

namespace JacquetBlocks

/-- Every remaining block has the same Weil label and parity as some original
block. This also covers a new predecessor absent at the original rank. -/
def Retains (φ Δ : Multiset (W × ℕ)) : Prop :=
  ∀ b n, (b,n) ∈ Δ → ∃ m, (b,m) ∈ φ ∧ n % 2 = m % 2

variable [DecidableEq W] {φ : Multiset (W × ℕ)} {v : W → ℕ → ℂ} (C : StarChain φ v)

theorem retainsA : Retains φ (residualA φ C.ρ C.d C.t C.m) := by
  have hd := C.mem C.d le_rfl C.dt rfl
  have hm : 0 < C.m := Multiset.count_pos.mpr hd
  have ht : C.d ≠ C.t → φ.count (C.ρ,C.t) = 1 := fun h =>
    C.single _ (lt_of_le_of_ne C.dt h) le_rfl C.parity
  intro b n h
  rcases (mem_residualA (ρ := C.ρ) (d := C.d) rfl hm ht).mp h with ⟨h,_⟩ | ⟨h,e⟩
  · exact ⟨n,h,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨C.d,hd,by omega⟩

theorem retainsB (h : C.CaseB) : Retains φ (residualB φ C.ρ C.d C.m) := by
  intro b n e
  have lo : 2 < C.d → (C.ρ,C.d-2) ∈ φ := fun gt => h.1.resolve_left (by omega)
  exact ⟨n,(mem_residualB (ρ := C.ρ) (d := C.d) rfl lo).mp e,rfl⟩

end JacquetBlocks

/-- Realize the new case in the packet family with the original dimension
function and distinguished label. Its assigned tempered occurrence is the
specified derivative, including the individual packet occurrence. -/
def JacquetTargetStatement : Prop :=
  StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) {y : Key K} {q : B.Presentation y}
    (L : TableLabels B W) (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} q L)
    (A : JacquetRank c.T q) {cat : BlockTraceCatalog B} {N : q.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} (M : A.Selected R N Q),
    StandardRange B → ok M.mark →
    ∀ G : StarGoodBlocks M.U,
    (∀ j, StarFactors.transportNames M.factors c.blocks.basis (Z.label j) = (G.block j).base) →
    JacquetBlocks.Retains c.X.φ₀ (TableOcc.param L Z.occ) →
    ∃ (b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
      (E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks L),
      E.occ = Z.occ ∧ b.key = y ∧ HEq b.pres q ∧ b.X.D = M.Y ∧ HEq b.mark M.mark ∧
      b.X.φ₀ = TableOcc.param L Z.occ ∧ b.X.dim = c.X.dim ∧ b.X.block = c.X.block ∧
      b.X.D.factors = A.factors ∧ b.X.D.b = c.X.D.b ∧ b.X.D.residual = c.X.D.residual ∧
      HEq b.X.D.eτ c.X.D.eτ ∧ (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ↔
        B.C.goodType (B.P b.key).group (b.pres.gl b.T.j))

end Langlands.Endoscopy.CoTempered
