import Langlands.Endoscopy.CoTempered.StarMatchedRow
import Langlands.Endoscopy.CoTempered.JacquetRankModel
import Langlands.Endoscopy.CoTempered.JacquetTarget
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # The selected smaller packet belongs to the common field range -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l s

namespace JacquetRank
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x} {q : B.Presentation y}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p} (R : JacquetRank T q)

private theorem one_sum {m : ℕ} (h : m = 1) (f : Fin m → ℕ) (j : Fin m) :
    (List.ofFn f).sum = f j := by
  subst h
  rw [List.sum_ofFn, Fin.sum_univ_one]
  exact congrArg f (Subsingleton.elim _ _)

include R in
/-- The same GL block contributes the same degree on both sides. -/
theorem ambient_lt (h : q.residual.G.degree < p.residual.G.degree) : y.G.degree < x.G.degree := by
  rw [p.balance,q.balance,one_sum R.one _ R.j,one_sum T.one _ T.j,R.block]
  exact Nat.add_lt_add_right h _

private theorem trivialAt {P : StarPlace.{u,t} V} (M : StarFieldModels P B)
    (x : Key K) (b : B.C.Block) (d : SL₂) :
    (B.block x.G x.field_eq b).val ((1,d),1) = 1 ↔ (M.rep b).val ((1,d),1) = 1 := by
  obtain ⟨e,he⟩ := M.models.compare x.G x.field_eq b
  have h := he 1 d 1
  rw [map_one] at h
  constructor
  · intro ha
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [h,ha,Units.val_one,Matrix.toLin'_one]
    ext z
    simp
  · intro ha
    apply Units.ext
    apply Matrix.toLin'.injective
    apply e.conj.injective
    rw [← h,ha,Units.val_one,Matrix.toLin'_one]
    ext z
    simp

include R in
/-- The swapped residual and the original GL block both have trivial
Deligne action. This holds at the new ambient index by the common models. -/
theorem ambient_co {P : StarPlace.{u,t} V} (M : StarFieldModels P B) (pres : ∀ z, B.Presents z)
    (co : x.G.CoTempered x.ψ) (d : B.Swap q.residual) : y.G.CoTempered y.ψ := by
  have a := (B.coTempered_iff_blocks x (pres x)).mp co
  have c := (B.coTempered_iff_blocks q.residual (pres _)).mp ⟨d.φ,d.tempered,d.swapped⟩
  apply (B.coTempered_iff_blocks y (pres y)).mpr
  intro b hb z
  rw [trivialAt M y]
  have gl (j : Fin q.t) : (M.rep (q.gl j)).val ((1,z),1) = 1 := by
    have hj : j = R.j := Fin.ext (by have := j.isLt; have := R.j.isLt; have := R.one; omega)
    rw [hj,R.block,← trivialAt M x]
    apply a
    rw [p.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨T.j,by simp,rfl⟩))))
  rw [q.blocks,Multiset.mem_add,Multiset.mem_add] at hb
  rcases hb with (hb | hb) | hb
  · exact (trivialAt M q.residual b z).mp (c b hb z)
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact gl j
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    change (M.rep (B.C.dualConj (q.gl j))).val ((1,z),1) = 1
    rw [q.selfDual]
    exact gl j

/-- Once the derivative has no bad part, neither does its co-tempered
preimage. Count the good indices separately from the full multiset. -/
theorem noBad {W : Type w} {L : TableLabels B W} (Z : JacquetTarget q L)
    (swap : SwapLabelsStatement.{t,v,k,i,g,r,o}) (pres : ∀ z, B.Presents z)
    (σ : Equiv.Perm B.C.Block) (ex : ExchangesAt B q.residual σ)
    (lin : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block q.residual.G q.residual.field_eq b).val z).val)) :
    (B.P q.residual).bad = 0 := by
  obtain ⟨_,_,eq,_⟩ := swap q.residual Z.row.swap.φ σ Z.row.swap.swapped (pres _) (pres _) ex lin
  have h : ((B.P q.residual).blocks.map σ).card = (B.P Z.row.swap.original).blocks.card :=
    congrArg Multiset.card eq
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,Z.good,Multiset.card_map,Multiset.card_add,
    Multiset.card_zero,Finset.card_val,Finset.card_univ,Fintype.card_congr Z.index] at h
  exact Multiset.card_eq_zero.mp (by omega)

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {F F' : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F}
    {base' : V ≃ₜ* localWeilGroup F'.F}

private theorem fixesOfEq (e : F' = F) (h : HEq base' base) (fixed : A.Fixes F base) :
    A.Fixes F' base' := by
  cases e
  cases eq_of_heq h
  exact fixed

private theorem labelsOfEq {W : Type w} {J : TableLabels B W}
    (e : F' = F) (h : HEq base' base)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : Key K)
    (temp : ∀ d : StarCoordinates F z.G base, Nonempty (TemperedBlockLabels J b z d))
    (d : StarCoordinates F' z.G base') :
    Nonempty (TemperedBlockLabels J (StarFactors.transportNames e b) z d) := by
  cases e
  cases eq_of_heq h
  exact temp d

end

section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels c} {y : Key G.extension}
    {q : (L.table G.extension).Presentation y} (R : JacquetRank c.T q)

local notation "B₀" => L.table G.extension

/-- The inducing occurrence downstairs uses the original choices of
Weil representatives and segment models on every cuspidal line. -/
def FieldSource {d : ((B₀).packet q.residual).Occ}
    (Q : StarSource (R.inducing Z.catalog) S d) : Prop :=
  HEq Q.weil A.E.weil ∧ HEq Q.segment A.E.segment

set_option maxHeartbeats 1400000 in
/-- Supply the range, good blocks and tempered labels required by the
two induction branches for every selection at the smaller inducing key. -/
theorem membership (field : StarFieldStatement.{u,g,max g r,i,o,t,v,k})
    (red : CompleteReducibilityStatement.{u}) (tensor : StarTensorStatement.{u,g,max g r,i,o,t,v,k})
    (swap : SwapLabelsStatement.{t,v,k,i,g,max g r,o})
    (range : StandardRange B₀) (lt : q.residual.G.degree < c.pres.residual.G.degree)
    (σ : Equiv.Perm (B₀).C.Block) (ex : ExchangesAt B₀ q.residual σ)
    (lin : LinearIndependent ℂ (fun b : (B₀).C.Block => fun z =>
      Matrix.trace (((B₀).block q.residual.G q.residual.field_eq b).val z).val))
    {J : TableLabels B₀ W} (labels : J = Z.M) (Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s} q J)
    {N : q.Counts} (Q : StarSource (R.inducing Z.catalog) S Y.inducing)
    (hq : R.FieldSource (Z := Z) Q) (M : R.Selected (L.ops G.extension) N Q) :
    starScope L G (A.domain (L.ops G.extension)) M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels J (StarFactors.transportNames M.factors c.blocks.basis)
      Y.row.swap.original M.U.field₀) := by
  have co := R.ambient_co A.M (L.presents _) c.inRange.1.2 Y.row.swap
  have fix : A.Fixes M.Y.factors M.U.base :=
    fixesOfEq M.factors M.base c.inRange.2.1
  refine ⟨⟨⟨.inr ((R.ambient_lt lt).trans_le c.inRange.1.bound),co⟩,
    fix,M.weil.trans hq.1,M.segments.trans hq.2⟩,?_,?_⟩
  · have good := (field red tensor A.M).2 M.U fix.1
      (fun b => (range.sign y q.residual ⟨q.same,_,q.balance⟩ b).symm)
      (L.presents _ _) (L.presents _ _) co (noBad Y swap (L.presents _) σ ex lin)
    obtain ⟨P,_⟩ := good
    exact ⟨P⟩
  · subst J
    apply labelsOfEq M.factors M.base
    intro d
    obtain ⟨P⟩ := Z.tempered Y.row.swap.original Y.row.swap.tempered ⟨d.move,d.agrees⟩
    exact ⟨⟨P.pos,P.dim,P.base,P.simple,P.label,P.trace_eq⟩⟩

end
end JacquetRank
end Langlands.Endoscopy.CoTempered
