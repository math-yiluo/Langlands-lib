import Langlands.Endoscopy.CoTempered.ChartCuts
import Langlands.Endoscopy.CoTempered.LeviCutProof

/-! # Choosing the two charts of a cut -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates

universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} {x y : Key K}
    {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}

/-- Two rows at the same key have the same packet level. -/
private theorem sameLevel (h : x = y) (X : A.Row x) (Z : A.Row y) : X.level = Z.level := by
  subst y
  suffices X = Z by rw [this]
  cases X with
  | mk _ c hc _ =>
    cases Z with
    | mk _ e he _ =>
      have eq : c = e := by
        ext g
        exact (hc g).trans (he g).symm
      subst e
      rfl

/-- A chart class of stages comes from an actual presentation in range. -/
private theorem isChart {d : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop}
    (h : AtParabolic Y d) :
    ∃ (z : Key K) (hz : InRange G z) (p : B.Presentation z),
      (Y z hz p).source.level = L ∧ (Y z hz p).target.level = M ∧ p.t = t ∧
      ∀ P, d P → FromChart Y z p P := by
  cases h with
  | chart z hz p => exact ⟨z, hz, p, rfl, rfl, rfl, fun P hP => .model hz P hP⟩

/-- The chart at a presentation in range, with its levels and count transported. -/
private theorem useChart (Y : A.Charts R G) (hx : InRange G x) (p : B.Presentation x)
    (hl : (Y x hx p).source.level = L) (hm : (Y x hx p).target.level = M) (ht : p.t = t) :
    ∃ d : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop,
      AtParabolic Y d ∧ ∀ P, d P → FromChart Y x p P := by
  subst L M t
  exact ⟨_, .chart x hx p, fun P hP => .model hx P hP⟩

/-- The GL blocks of a model are those of its underlying presentation. -/
private theorem chartBlock {p : B.Presentation x}
    {P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t} (h : FromChart Y x p P)
    (ht : p.t = t) (j : Fin t) : P.block j = p.gl (Fin.cast ht.symm j) := by
  cases h with
  | model hx P hP =>
    obtain ⟨T, N, S, _, rfl⟩ := hP
    rfl

set_option maxHeartbeats 1600000 in
/-- The factorization of charts follows from the construction of the inner and
outer presentations in `LeviCutStatement`. -/
theorem chartCutsOf (cut : LeviCutStatement.{u,v,w,i,g,r,o}) :
    ChartCutsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R G A Y middle co perm desc L M t d hd
  obtain ⟨x, hx, p, hl, hm, ht, direct⟩ := isChart hd
  obtain ⟨y, same, hi, ho, blocks⟩ := middle x hx p t ht
  obtain ⟨_, lt, ⟨q, hq, eq, keep⟩, ⟨s, hs, es, last⟩⟩ :=
    cut B x p t ht y same hi ho blocks
  have hy : InRange G y := by
    have le : x.G.degree ≤ G.degree :=
      hx.1.elim (fun h => le_of_eq (congrArg Index.degree h)) Nat.le_of_lt
    refine ⟨.inr (lt.trans_le le), ?_⟩
    have c := co x hx s
    rwa [es] at c
  let U := (Y y hy q).target.level
  obtain ⟨i₀, hI, inner⟩ := useChart Y hy q ((sameLevel eq _ _).trans hl) (L := L)
    (M := U) rfl hq
  obtain ⟨o₀, hO, outer⟩ := useChart Y hx s (L := U) (M := M)
    (sameLevel es _ (Y y hy q).target) ((sameLevel rfl _ (Y x hx p).target).trans hm) hs
  refine ⟨U, i₀, o₀, hI, hO, ?_⟩
  intro P hp
  have modP := direct P hp
  refine ⟨perm p P modP, ?_⟩
  intro I O hI' hO'
  have modI := inner I hI'
  have modO := outer O hO'
  apply desc p q s eq es P I O modP modI modO
  · intro j
    exact (chartBlock modI hq j).trans ((keep j).trans (chartBlock modP ht j.castSucc).symm)
  · exact (chartBlock modO hs 0).trans ((last 0).trans (chartBlock modP ht (Fin.last (t+1))).symm)

/-- Realizations of the middle keys, residual co-temperedness and the two
operator comparisons supply the factorization of charts. -/
theorem chartCuts : ChartCutsStatement.{u,v,w,i,g,r,o,a} :=
  chartCutsOf leviCut

end Langlands.Endoscopy.CoTempered
