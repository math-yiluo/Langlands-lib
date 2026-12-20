import Langlands.Endoscopy.Weighted.DiagramNeutral

/-! # Root matching on the simply connected cover -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

/-- Correspondence of roots under the two covering maps, with the
indivisible representatives and periods used in the root table. -/
structure DiagramRootCover (C : DiagramAmbient P H G) where
  idx : E.I ≃ G.I
  root : ∀ k y, E.datum.root' k y = G.datum.root' (idx k) (C.e y)
  coroot : ∀ k, C.e (E.datum.coroot k) = G.datum.coroot (idx k)
  second : ∀ b, T.e₂ (B.datum.coroot b) = C.h (H.datum.coroot (C.secondIndex b))
  row : ∀ i, ∃ o : DiagramRootOrbit C, o.α = P.ambient i ∧ o.length = P.d i ∧
    (o.Multipliable ↔ P.row i ≠ .typeOne)

namespace DiagramRootCover
variable (c : DiagramRootCover C) (h : DiagramFolding C)

include c h in
/-- The second coroot formula in the table recovers the coroot of
the barred root in the full ambient lattice. -/
theorem barred_coroot (i : A.I) : T.f (T.e₂ (B.datum.coroot (P.matchRoot i))) =
    C.g (G.datum.coroot (C.barredIndex i)) := by
  classical
  obtain ⟨o, ho, hd, hm⟩ := c.row i
  rw [P.secondCoroot, ← hd, ← ho]
  have hb (y) : G.datum.root' (C.barredIndex i) y =
      (P.row i).secondRootFactor • diagramRestriction C o.α y := by rw [ho]; exact C.barred i y
  by_cases ht : P.row i = .typeTwoMinus
  · have hdbl (y) : G.datum.root' (C.barredIndex i) y = 2 * diagramRestriction C o.α y := by
      rw [hb, ht, DiagramRootCase.secondRootFactor, two_smul, two_mul]
    rw [h.double o _ hdbl, ht]
    simp [DiagramRootCase.firstCorootFactor, DiagramRootCase.normFactor, DiagramRootOrbit.normCoroot]
  · have hs (y) : G.datum.root' (C.barredIndex i) y = diagramRestriction C o.α y := by
      rw [hb]
      cases he : P.row i <;> first | exact (ht he).elim | simp [DiagramRootCase.secondRootFactor]
    rw [h.single o _ hs]
    suffices (P.row i).firstCorootFactor * (P.row i).normFactor =
        (if o.Multipliable then 2 else 1 : ℕ) by rw [this]; rfl
    cases he : P.row i <;> first | exact (ht he).elim |
      simp [hm, he, DiagramRootCase.firstCorootFactor, DiagramRootCase.normFactor]

/-- Image of a barred endoscopic root in the simply connected system. -/
def mate (j : H.I) : E.I :=
  c.idx.symm (C.barredIndex (P.matchRoot.symm (C.secondIndex.symm j)))

theorem mate_index (i : A.I) : c.idx (c.mate (C.secondIndex (P.matchRoot i))) = C.barredIndex i := by
  simp [mate]

include h in
theorem mate_matches (j : H.I) : C.MatchesRoot (c.mate j) j := by
  obtain ⟨b, rfl⟩ := C.secondIndex.surjective j
  obtain ⟨i, rfl⟩ := P.matchRoot.surjective b
  constructor
  · apply T.inj_f
    rw [← c.second, c.barred_coroot h, ← C.lift, c.coroot, c.mate_index]
  · intro y
    rw [c.root, c.mate_index, C.second]

include h in
theorem mate_injective : Function.Injective c.mate := by
  intro j k he
  apply H.datum.coroot.injective
  apply C.h.injective
  rw [← (c.mate_matches h j).1, ← (c.mate_matches h k).1, he]

variable {K : Type} [Field K]

include c h in
/-- The coroot kernel of the restricted point is exactly the image
of the endoscopic system, with roots and coroots matched together. -/
theorem neutral_iff {ε : D'.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}
    (hc : HasDiagramCentralizerRoots C ε) (hf : HasDiagramFirstRoots C ε s)
    (hnorm : ∀ α, ∃ ψ, IsDiagramNorm T α ψ)
    (hper : ∀ α, ¬DiagramHasHalfRoot C α → ∀ β,
      (∀ y, diagramRestriction C β y = 2 * diagramRestriction C α y) →
      Function.minimalPeriod T.θ.indexEquiv α = 2 * Function.minimalPeriod T.θ.indexEquiv β)
    (k : E.I) : T.dualPoint s (ofAdd (E.datum.coroot k)) = 1 ↔ ∃ j, C.MatchesRoot k j := by
  rw [C.dualPoint_apply, c.coroot, h.neutral_iff hc hnorm hper hf]
  constructor
  · rintro ⟨i, hi⟩
    have he := c.idx.injective ((c.mate_index i).trans hi)
    exact ⟨_, he ▸ c.mate_matches h (C.secondIndex (P.matchRoot i))⟩
  · rintro ⟨j, hj⟩
    have he := E.datum.coroot.injective (hj.1.trans (c.mate_matches h j).1.symm)
    rw [he, mate, Equiv.apply_symm_apply]
    exact ⟨_, rfl⟩

theorem root_value (k : E.I) (z : K ⊗[ℤ] E.Y) :
    diagramToralPoint E K z (E.datum.root k) =
      diagramToralPoint G K (C.e.baseChange K z) (G.datum.root (c.idx k)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x y =>
    rw [LinearMap.baseChange_tmul]
    change x * algebraMap ℤ K (E.datum.root' k y) =
      x * algebraMap ℤ K (G.datum.root' (c.idx k) (C.e y))
    rw [c.root]

include h in
theorem mate_value (j : H.I) (z : K ⊗[ℤ] H.Y) :
    diagramToralPoint H K z (H.datum.root j) =
      diagramToralPoint E K (C.h.toLinearMap.baseChange K z) (E.datum.root (c.mate j)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x y =>
    rw [LinearMap.baseChange_tmul]
    change x * algebraMap ℤ K (H.datum.root' j y) =
      x * algebraMap ℤ K (E.datum.root' (c.mate j) (C.h y))
    rw [(c.mate_matches h j).2]

include c in
theorem regular_iff (z : K ⊗[ℤ] E.Y) : ToralRegular (diagramToralPoint E K z) ↔
    ToralRegular (diagramToralPoint G K (C.e.baseChange K z)) := by
  unfold ToralRegular
  simp_rw [c.root_value]
  constructor
  · intro hr i
    obtain ⟨k, rfl⟩ := c.idx.surjective i
    exact hr k
  · exact fun hr k => hr (c.idx k)

include c h in
theorem barred_regular (z : K ⊗[ℤ] H.Y)
    (hr : ToralRegular (diagramToralPoint E K (C.h.toLinearMap.baseChange K z))) :
    ToralRegular (diagramToralPoint H K z) := by
  intro j
  rw [c.mate_value h]
  exact hr (c.mate j)

/-- The point obtained by matching the barred element has last
central coordinate zero. -/
theorem barred_coordinates (x : K ⊗[ℤ] B.Y) (y : DiagramCenter K H) :
    C.e.baseChange K (C.h.toLinearMap.baseChange K (diagramBarredCoordinates K C (x, y))) =
    diagramSecondCoordinates K C (x, y, 0) := by
  have he : C.h.toLinearMap.comp (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap) =
      T.e₂.toIntLinearMap := by
    ext b
    exact C.h.apply_symm_apply _
  simp only [diagramBarredCoordinates, diagramSecondCoordinates, diagramCentralSum,
    LinearMap.coprod_apply, map_add, map_zero, add_zero, LinearMap.baseChange_comp,
    LinearMap.comp_apply]
  have he' := congrArg (fun f : B.Y →ₗ[ℤ] E.Y => f.baseChange K x) he
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at he'
  rw [he']

end DiagramRootCover
end Langlands.Endoscopy.Weighted
