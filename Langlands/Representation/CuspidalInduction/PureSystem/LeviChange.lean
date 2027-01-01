import Langlands.Representation.CuspidalInduction.PureSystem.Criterion

/-! Restriction of induced classes at two points of the same plane. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0} (uK : D.InvertibleLevels κ)
  {F : Model D b} {E : Model D s} (d : Lower D F E)
  {x y : T} {N : S κ E.L} {Y : S κ F.L}

include uK in
theorem Lower.constituent (hy : y ∈ F.pts) (sn : N.IsIrreducible) :
    ∃ Y : S κ F.L, Y.IsIrreducible ∧ Appears Y (restr d.le N) := by
  let _ := F.compact
  obtain ⟨Y,sy,f,inj⟩ := Blocks.constituent ((F.atPt y hy).levi_units (uK y b)) d.le N sn
  let _ := Blocks.nontrivial sy
  obtain ⟨v,hv⟩ := exists_ne (0 : Y)
  exact ⟨Y,sy,f,v,fun h => hv (inj (h.trans (map_zero _).symm))⟩

/-- Every simple constituent on the smaller Levi yields a constituent after induction. -/
theorem Lower.appears (hx : x ∈ E.pts) (hy : y ∈ F.pts) (le : D.K y b ≤ D.K x s)
    (sy : Y.IsIrreducible) (a : Appears Y (restr d.le N)) :
    Appears (inducedAt (fun z => uK z b) F y hy Y)
      (restr le (inducedAt (fun z => uK z s) E x hx N)) := by
  let _ := F.compact
  let _ := E.compact
  let A := E.atPt x hx
  let B := F.atPt y hy
  obtain ⟨f,w,nz⟩ := a
  have ne : hom f ≠ 0 := fun e => nz (by rw [e]; rfl)
  have inj := (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom f)).resolve_right ne
  have up : B.D.U.map (D.K y b).subtype ≤ A.D.U.map (D.K x s).subtype := by
    rw [B.pos,A.pos,d.pos]
    exact inf_le_inf_left _ le
  have down : B.D.V.map (D.K y b).subtype ≤ A.D.V.map (D.K x s).subtype := by
    rw [B.neg,A.neg,d.neg]
    exact inf_le_inf_left _ le
  obtain ⟨v,hv,hne⟩ := Blocks.change_depth (uK y b) (B.levi_units (uK y b)) (uK x s)
    A.D B.D (Subgroup.inclusion le) (Blocks.cont_sub le) (Subgroup.inclusion d.le)
    (Blocks.cont_sub d.le) (fun _ => rfl) (Blocks.factors_le le _ _ up)
    (Blocks.factors_le le _ _ down) A.product B.product N Y sy f inj _
    ((resIndIso A.D (uK x s) (A.levi_units (uK x s)) A.product).app N)
  by_contra hn
  have bot : Blocks.block (inducedAt (fun z => uK z b) F y hy Y)
      (restr le (inducedAt (fun z => uK z s) E x hx N)) ≤ ⊥ := by
    apply Blocks.least
    exact fun g t => (Submodule.mem_bot κ).mpr (Classical.byContradiction fun h => hn ⟨g,t,h⟩)
  exact hne ((Submodule.mem_bot κ).mp (bot hv))

theorem Lower.enters {e : System D κ b l} (hs : s < b) {n : ℕ}
    (hx : x ∈ E.pts) (hy : y ∈ F.pts) (i : (D.grid b l).A.face x y)
    (rank : (D.grid b l).A.grade y = n)
    {B : Model D b} (offer : B ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y))
    (pos : B.U = F.U) (neg : B.Q = F.Q)
    (sn : N.IsIrreducible) (sy : Y.IsIrreducible) (a : Appears Y (restr d.le N))
    (keep : (e.atPoint y).keep (inducedAt (fun z => uK z b) F y hy Y)) :
    (e.pureAt hs n x).keep (inducedAt (fun z => uK z s) E x hx N) := by
  have sm := inducedAt_simple (fun z => uK z s) E hx sn
  refine ⟨y,rank,i,⟨sm,_,keep,d.appears uK hx hy _ sy a⟩,B,offer,?_⟩
  rw [pos,neg,← d.pos,← d.neg]
  exact (pureAlong_iff uK E hx sm).mpr ⟨N,sn,⟨Iso.refl _⟩⟩

end CuspidalInduction.LocalCenter
