import Langlands.Endoscopy.CoTempered.JacquetDerivativeRow
import Langlands.Endoscopy.CoTempered.JacquetSource

/-! # The inducing row of the smaller packet on the common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates PacketTable.AubertFamily
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l s

namespace JacquetPreimage
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
    {W : Type w} {J : TableLabels B W} {τ : TableOcc B} {n : ℕ}
    {F : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B n} {A : U.Bases}

private theorem coordinatesAt {P : StarPlace.{u,t} V} {M : StarFieldModels P B}
    (names : WeilLabels A M) (full : Function.Surjective names.names)
    (hp : F.place base = P) (b : W ↪ (F.place base).Label)
    (D : JacquetPreimage q τ) (h : τ.key.G.degree ≤ n)
    (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    (σ : Equiv.Perm B.C.Block) (ex : ExchangesAt B q.residual σ)
    (comp : SwapComponent σ (D.row U h).swap) (pres : ∀ z, B.Presents z)
    (lin : LinearIndependent ℂ (fun d : B.C.Block => fun z =>
      Matrix.trace ((B.block q.residual.G q.residual.field_eq d).val z).val))
    (e : StarCoordinates F q.residual.G base)
    (temp : ∀ y : Key K, y.G.Tempered y.ψ → ∀ e' : StarCoordinates F y.G base,
      Nonempty (TemperedBlockLabels J b y e')) :
    ∃ basis : W ↪ U.R.Class, Nonempty (Coordinates (D.row U h) J basis) := by
  subst P
  exact ⟨_,⟨fieldCoordinates names full b D h labels σ ex comp pres lin e temp⟩⟩

end JacquetPreimage

variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {τ : TableOcc (L.table G.extension)}

local notation "B₀" => L.table G.extension

set_option maxHeartbeats 1600000 in
/-- Output at the assigned inducing occurrence. The selected source, the
swapped labels and the membership test refer to the same target. -/
structure JacquetField (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} B₀ G.degree)
    (T : JacquetTable B₀ W) (Z : StarRowLabels c) (D : JacquetRetained.Smaller c.T τ) where
  Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s} D.q T.L
  occ : Y.occ = τ
  dual : Y.dual = U.J
  swapped : ∀ j w d, Matrix.trace (((B₀).block D.q.residual.G D.q.residual.field_eq
    (((B₀).P Y.row.swap.original).block (Y.index j))).val ((w,d),1)).val =
    Matrix.trace (((B₀).block D.q.residual.G D.q.residual.field_eq
      (((B₀).P D.q.residual).block j)).val ((w,1),d)).val
  N : D.q.Counts
  realization : (L.ops G.extension).Realizes D.q N
  R : JacquetRank c.T D.q
  Q : StarSource (R.inducing Z.catalog) S Y.inducing
  inputs : ExistenceInputs N S Q.ρ c.X.D.factors.a c.X.D.factors.b
  line : Q.ρ = c.mark.ρ
  source : R.FieldSource (Z := Z) Q
  same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ
  blocks : ∀ M : R.Selected (L.ops G.extension) N Q,
    starScope L G (A.domain (L.ops G.extension)) M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
      Y.row.swap.original M.U.field₀)

namespace JacquetField

set_option maxHeartbeats 3000000 in
/-- Use the row of the transposed derivative. The standard module input
is requested only within range and on the retained cuspidal line. -/
theorem ofRow {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} B₀ G.degree}
    (field : StarFieldStatement.{u,g,max g r,i,o,t,v,k})
    (red : CompleteReducibilityStatement.{u}) (tensor : StarTensorStatement.{u,g,max g r,i,o,t,v,k})
    (catalog : StarCatalogStatement.{t,v,k,i,g,max g r,o,u})
    (exchange : FieldExchangeStatement.{u,t,v,k,i,g,max g r,o})
    (swap : SwapLabelsStatement.{t,v,k,i,g,max g r,o})
    (src : StarSourceFieldStatement.{u,g,max g r,i,o,t,v,k,l})
    (range : StandardRange B₀) (M : StarRowModels.{u,g,r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
    (T : JacquetTable B₀ W) (Z : StarRowLabels c) (labels : T.L = Z.M)
    (D : JacquetRetained.Smaller c.T τ)
    (standard : InRange G D.y → ∀ d : ((B₀).packet D.q.residual).Occ,
      ∃ (N : D.q.Counts) (j : Fin D.q.t) (X : StarStandardRow A.M A.E D.q j d),
        (L.ops G.extension).Realizes D.q N ∧ X.ρ = c.mark.ρ ∧
        ExistenceInputs N S X.ρ 1 ⟨_,(B₀).C.arthurPos (D.q.gl j)⟩) :
    Nonempty (JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} (c := c) U T Z D) := by
  have bound : τ.key.G.degree ≤ G.degree := by
    have h := D.strict.le.trans ((residualBound c.pres).trans c.inRange.1.bound)
    rw [D.residual] at h
    exact h
  obtain ⟨σ,hσ,_,ex,_⟩ := exchange A.M M.coordinates M.closed
  have lin := (catalog M.coordinates A.M.models (field red tensor A.M).1).2 D.q.residual
  have comp := M.component σ hσ D.q.residual (D.preimage.bound bound) D.preimage.co
  have temp : ∀ x : Key G.extension, x.G.Tempered x.ψ →
      ∀ e : StarCoordinates c.X.D.factors x.G c.T.base,
        Nonempty (TemperedBlockLabels T.L c.blocks.basis x e) := by
    rw [labels]
    exact Z.tempered
  obtain ⟨b,⟨E⟩⟩ := JacquetPreimage.coordinatesAt M.labels M.full c.inRange.2.1.1
    c.blocks.basis D.preimage bound swap σ (ex _) comp (L.presents _)
    lin (Z.coordinates D.q.residual).some temp
  let Y := D.preimage.target U bound M.assigned E
  obtain ⟨N,j,X,real,line,inputs⟩ := standard (D.inRange Y.row.swap) Y.inducing
  obtain ⟨R,Q,hρ,_,_,_,hq,hQ⟩ := D.source src M.coordinates Z Y.row.swap X line inputs
  have eq : Q.weil = c.mark.ordinary.weil := eq_of_heq (hq.1.trans c.inRange.2.2.1.symm)
  exact ⟨⟨Y,D.preimage.target_occ U bound M.assigned E,rfl,
    D.preimage.target_trace U bound M.assigned E,N,real,R,Q,hQ,hρ,hq,fun j _ => congrFun eq j.ρ,
    R.membership field red tensor swap range D.strict σ (ex _) lin labels Y Q hq⟩⟩

end JacquetField
end Langlands.Endoscopy.CoTempered
