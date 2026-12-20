import Langlands.Endoscopy.Weighted.DiagramRootCover
import Langlands.Endoscopy.Weighted.DiagramLieParameter

/-! # Covering roots from the pinned maps of the diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalDuality

namespace DiagramRootCover
section Rows
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ}
  (h : DiagramFolding C) (hc : HasDiagramCentralizerRoots C ε)

include h hc in
/-- For an indivisible representative of the correct period, the row
of the table detects whether its double occurs. -/
theorem multipliable (i : A.I) (o : DiagramRootOrbit C) (ho : o.α = P.ambient i)
    (hd : o.length = P.d i) : o.Multipliable ↔ P.row i ≠ .typeOne := by
  classical
  by_cases ht : P.row i = .typeTwoMinus
  · have hj : G.datum.root' (C.barredIndex i) ∈ Set.range G.datum.root' := ⟨_, rfl⟩
    rw [hc] at hj
    obtain ⟨β, _, hβ⟩ := hj
    have he : diagramRestriction C β = G.datum.root' (C.barredIndex i) := hβ
    refine iff_of_true ⟨β, fun y => ?_⟩ (by simp [ht])
    rw [he, C.barred, ht, ho]
    simp [DiagramRootCase.secondRootFactor, diagramRestriction, two_mul]
  have hfac : (P.row i).secondRootFactor = 1 := by
    cases he : P.row i <;> first | exact (ht he).elim | rfl
  have hs (y) : G.datum.root' (C.barredIndex i) y = diagramRestriction C o.α y := by
    rw [C.barred, hfac, one_smul, ho]
    rfl
  have hG : G.datum.root' (C.barredIndex i) (G.datum.coroot (C.barredIndex i)) = 2 :=
    G.datum.root_coroot_two _
  rw [hs, diagramRestriction, LinearMap.comp_apply, h.single o _ hs, map_nsmul] at hG
  have hB := B.datum.root_coroot_two (P.matchRoot i)
  rw [P.secondRoot, hfac, one_smul, P.secondCoroot, ← hd, ← ho, map_nsmul] at hB
  change ((P.row i).firstCorootFactor * (P.row i).normFactor) •
    D.datum.root' o.α o.normCoroot = 2 at hB
  by_cases hm : o.Multipliable <;> cases hr : P.row i <;>
    simp [hm, hr, DiagramRootCase.firstCorootFactor, DiagramRootCase.normFactor] at hG hB ht ⊢ <;> omega

end Rows

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {b g a l : DiagramPinned F K} {D D' A : BasedDatum.{0,0,0}}
  {T : DiagramTorusMaps D D' a.datum A b.datum} {P : DiagramRootTable T}
  {C : DiagramAmbient P l.datum g.datum} {S : CommGroupScheme (Spec (CommRingCat.of F))}
  (R : DiagramRootChart C K S)

/-- The root identification on the ambient derived cover and the coroot
map on the barred endoscopic derived cover determine the covering data. -/
def ofPinned (h : DiagramFolding C) {ε : D'.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots C ε)
    (hi : ∀ i, ¬DiagramHasHalfRoot C (P.ambient i))
    (hd : ∀ i, Function.minimalPeriod T.θ.indexEquiv (P.ambient i) = P.d i)
    {f : a.group ⟶ g.group} (idx : a.datum.I ≃ g.datum.I)
    (h₁ : IsDiagramLieCover a.pin g.pin f C.e idx)
    {j : b.group ⟶ l.group} (h₂ : IsDiagramLieCover b.pin l.pin j
      (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap) C.secondIndex) : DiagramRootCover C where
  idx := idx
  root k y := (h₁.roots k y).symm
  coroot := h₁.coroots
  second k := (C.h.apply_symm_apply _).symm.trans (congrArg C.h (h₂.coroots k))
  row i := by
    obtain ⟨ξ, hξ⟩ := R.norms (P.ambient i)
    let o : DiagramRootOrbit C := ⟨_, hi i, ξ, hξ, R.period _ (hi i)⟩
    exact ⟨o, rfl, hd i, multipliable h hc i o rfl (hd i)⟩

end DiagramRootCover
end Langlands.Endoscopy.Weighted
