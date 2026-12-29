import Langlands.Endoscopy.Classification.ProperPairComparison
import Langlands.Endoscopy.Classification.CommonMarking

/-! # Covering the ordered representatives in proper descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection SimultaneousTransfer Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i g r o a l α β γ

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}

/-- Choose one comparison per representative having a repeated self-dual
block on some side. The removed block and side may vary with the representative. -/
def PairCover (R : D.Operators) (x : Key K) : Prop :=
  ∀ s, ¬ B.SimpleSides x s → ∃ (p : B.Presentation x) (b : B.C.Block)
      (A : D.FactorPair s (project p.keep s) b),
    p.Together s A.side ∧ Nonempty (PairComparison.{u,v,w,i,g,r,o,a,l} R p A) ∧ A.TopTests R

/-- With the two splittings aligned, compare the charts on the given side
for any realization of the one-block presentation of that factor. -/
def AlignedPairs (R : D.Operators) (x : Key K) : Prop :=
  ∀ s, ¬ B.SimpleSides x s → ∃ (p : B.Presentation x) (j : Fin p.t) (δ : ZMod 2),
    p.t = 1 ∧ p.Together s δ ∧ D.PairAlignment s (project p.keep s) (p.gl j) δ ∧
    ∀ A : D.FactorPair s (project p.keep s) (p.gl j), A.side = δ →
      Nonempty (PairComparison.{u,v,w,i,g,r,o,a,l} R p A) ∧ A.TopTests R

theorem PairCover.of_alignment (F : B.FactorCatalog)
    (h : AlignedPairs.{u,v,w,i,g,r,o,a,l} R x) : PairCover.{u,v,w,i,g,r,o,a,l} R x := by
  intro s hs
  obtain ⟨p,j,δ,ht,hp,ha,hc⟩ := h s hs
  obtain ⟨A,he⟩ := PairAlignment.pair F ht j hp ha
  exact ⟨p,p.gl j,A,he.symm ▸ hp,hc A he⟩

theorem ProperDescent.of_pairs (F : B.FactorCatalog) (pairs : B.PairRemoval x)
    (ht : ¬ x.G.Tempered x.ψ) (pr : PrincipalReduction.{u,v,w,i,g,r,o,a} R x)
    (cover : PairCover.{u,v,w,i,g,r,o,a,l} R x)
    (geo : ∀ s, B.SimpleSides x s → D.OverlapGeometry.{u,v,w,i,g,max g r,o,a,α,β,γ} x s)
    (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    ProperDescent.{u,v,w,i,g,r,o,a,α,β,γ} R x := by
  refine ⟨pairs,F.presents x,ht,F.involutive.injective,pr,?_,geo⟩
  rintro s ⟨q,hq,hpad⟩
  have hn : ¬ B.SimpleSides x s := fun h => h.no_padding (p := q) (by omega) hpad
  obtain ⟨p,b,A,hs,⟨M⟩,top⟩ := cover s hn
  exact M.ordered hs ord lower top

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {K : Option (Quadratic (localWeilGroup F))} {x : Key K}

theorem InductionCatalog.factorCatalog (cat : L.InductionCatalog.{u,v,w,i,r,o,a} F K) :
    (L.table K).FactorCatalog := by
  have ss := (InductionCatalog.refinement (F := F) (L := L) cat).semisimple
  obtain ⟨⟨A⟩,_,_,_,M,_⟩ := cat
  exact PacketTable.FactorCatalog.of_tensor M A ss (L.presents K)

/-- The word packets are used only below the standard degree of the target.
The full-degree ordered calculation uses the finite tests in `AlignedPairs`. -/
theorem proper_pair_descent (cat : L.row.InductionCatalog.{u,v,w,i,r,o,a} F K)
    (lower : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller x.G → ∀ φ, L.WordPacket H φ)
    (ht : ¬ x.G.Tempered x.ψ) (pr : PrincipalReduction.{u,v,w,i,u,r,o,a} (L.row.ops K) x)
    (aligned : AlignedPairs.{u,v,w,i,u,r,o,a,l} (L.row.ops K) x)
    (geo : ∀ s, (L.table K).SimpleSides x s →
      (L.row.transfer K).OverlapGeometry.{u,v,w,i,u,max u r,o,a,α,β,γ} x s)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r}) :
    ProperDescent.{u,v,w,i,u,r,o,a,α,β,γ} (L.row.ops K) x := by
  have catalog := InductionCatalog.factorCatalog.{u,v,w,i,r,o,a} (F := F) (L := L.row) cat
  have pairs := (InductionCatalog.consequences F L.row cat).2.2 x
  exact ProperDescent.of_pairs.{u,v,w,i,u,r,o,a,l,α,β,γ} catalog pairs ht pr
    (PairCover.of_alignment catalog aligned) geo (WordPacket.compatible lower) ord

end LocalSystem
end Langlands.Endoscopy.Classification
