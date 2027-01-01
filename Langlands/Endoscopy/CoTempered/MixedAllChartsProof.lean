import Langlands.Endoscopy.CoTempered.MixedAllCharts

/-! # Row pairs and principal transfers from charted families -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllCharts
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l uc ul n m z
set_option maxHeartbeats 4200000

section
variable {hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {R : MixedOperators.RowContext.{u,uc,ul} F E}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}} {J : B.Duality}
    {a b : Key K}

/-- The charts give both GL matchings and hence a row pair via `pairs`.
For every row pair, apply the Levi hypotheses to the change selected by `hK`. -/
theorem positive {nn : ℕ} {d : Fin nn → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (h : Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Z a b)
    (square : TerminalSquareStatement.{u,ul,uc})
    (xu : TransportXuStatement.{t,v,k,i,g,r,o,a,u,ul,z})
    (pairs : GLMatching R.σ R.square R.ψ R.c D Z a →
      GLMatching R.σ R.square R.ψ R.c D (fun j => swapRep (Z j)) b →
      Nonempty (RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b)) :
    PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} R.σ R.square R.continuous R.ψ R.c D J Z a b := by
  cases h with
  | mk C levis =>
    have ha := C.src.glMatching
    have hb := C.tgt.glMatching
    refine ⟨ha, hb, pairs ha hb, fun P => ?_⟩
    let Y := (hK R.continuous C P).choose
    exact ⟨Y, P.β_sq square, Y.principal_of_levis xu J (levis P)⟩

/-- A charted family of positive total degree gives a signed principal identity.
Use the tempered sign for a tempered family and ordinary exchange for a family
with one mixed block. This step is independent of `ToGL`. -/
theorem principalRows {nn : ℕ} {d : Fin nn → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (lem : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,z}) (group : a.G = b.G) (nz : a.G.degree ≠ 0)
    (degree : (∑ j, d j) = b.G.degree) (hd : ∀ j, 0 < d j)
    (parity : ∃ ε, ∀ j, R.Parity (Z j) ε)
    (shape : (∀ j, TemperedA (Z j)) ∨ ∃ k, (∀ j, j ≠ k → TemperedA (Z j)) ∧
      Nonempty (MixedOperators.Shape (Z k)))
    (charts : Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Z a b) :
    ∃ β : ℂ, β ^ 2 = 1 ∧ ∃ Y : KeyChange.{g,r,i,o,t,v,k,a,u,ul} D (fieldData F E) a b β,
      D.PrincipalAubert a J (D.L a).extendedTheta Y.twisted := by
  obtain ⟨ε, hp⟩ := parity
  have hn : 0 < ∑ j, d j := by
    rw [degree, ← group]
    exact Nat.pos_of_ne_zero nz
  obtain ⟨src⟩ := R.existsRow lem.rows (X := Z) hp hn
  obtain ⟨tgt⟩ := R.existsRow lem.rows (X := fun j => swapRep (Z j)) (ε := ε)
    (fun j => MixedOperators.swap_parity R.lift (Z j) (hp j)) hn
  have rows := positive charts lem.square lem.principal (by
    intro ha hb
    obtain ⟨sa⟩ := ha src
    obtain ⟨sb⟩ := hb tgt
    rcases shape with ht | ⟨k, ht, ⟨hs⟩⟩
    · exact ⟨⟨src, tgt, degree, sa, sb, MixedCross.sign R.lift Z,
        lem.tempered R Z hp ht hd src tgt⟩⟩
    · exact ⟨RowPair.ofOrdinary lem.mixed k ht hs hd R.full src tgt degree sa sb⟩)
  obtain ⟨_, _, ⟨P⟩, hpairs⟩ := rows
  obtain ⟨Y, sq, hY⟩ := hpairs P
  exact ⟨P.β, sq, Y, hY⟩

private theorem principal (h : Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J a b)
    (lem : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,z}) (group : a.G = b.G) (nz : a.G.degree ≠ 0) :
    PrincipalComparison.{u,g,r,i,o,t,v,k,a,ul} D (fieldData F E) J a b := by
  obtain ⟨hm, nn, d, Z, degree, hd, hp, shape, charts⟩ := h
  exact ⟨hm, principalRows lem group nz degree hd hp shape charts⟩

end

/-- Construct `MixedAllSource.Data` for the given move and duality. The full
and shortened hatted lists share the same mixed block. At other labels each
side requiring a principal comparison supplies its own charted family. -/
theorem allCharts : AllChartsStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} := by
  intro hK lem V _ _ K L G Λ S W _ ok c C dual hρ hg I P T U X E A d
  have split : d.ctx.σ = 1 ↔ c.X.D.factors.lift = none := by
    rw [← d.lift]
    exact d.ctx.trivial
  refine ⟨{
    σ := d.ctx.σ
    hσ := d.ctx.square
    continuous := d.ctx.continuous
    split := split
    ψW := d.ctx.ψ
    invariant := d.ctx.invariant
    cor := d.ctx.c
    full := d.ctx.full
    classes := d.classes
    classes_dual := d.classes_dual
    classes_block := d.classes_block
    parity := d.parity
    oldParity := d.oldParity
    glParity := d.glParity
    τ := d.τ
    trivial := d.trivial
    constituent := d.constituent
    mixed := d.mixed
    rows := ?_
    matching := d.matching
    zero := d.zero
    pos := fun s h0 h1 hn => principal (d.pos s h0 h1 hn) lem (A.pos s).group hn
    neg := fun s h0 h1 hn ht => principal (d.neg s h0 h1 hn ht) lem (A.neg s).group hn
  }⟩
  intro Y hY
  obtain ⟨whole, plus⟩ := d.rows Y hY
  obtain ⟨shape⟩ := MixedAmbientFamily.shape (c := c) (C := C) (E := E)
    lem.shape d.τ d.trivial d.constituent d.mixed Y
  obtain ⟨wholeDegree, plusDegree⟩ := lem.degrees (J := L.transfer K) P A.facts.minus Y hY
  constructor
  · apply positive whole lem.square lem.principal
    exact exists_rowPair_whole d.ctx.σ d.ctx.square d.ctx.continuous split d.ctx.ψ
      d.ctx.invariant d.ctx.c d.ctx.full Y (L.transfer K) lem.rows lem.mixed hY.2.1 shape
      (by rw [map_zero]; exact wholeDegree)
  · apply positive plus lem.square lem.principal
    exact exists_rowPair_plus d.ctx.σ d.ctx.square d.ctx.continuous split d.ctx.ψ
      d.ctx.invariant d.ctx.c d.ctx.full Y (L.transfer K) lem.rows lem.mixed hY.2.1 shape
      (by rw [AddEquiv.apply_symm_apply]; exact plusDegree)

end Langlands.Endoscopy.CoTempered.MixedAllCharts
