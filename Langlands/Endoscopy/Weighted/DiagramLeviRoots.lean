import Langlands.Endoscopy.Weighted.DiagramRootCover
import Langlands.Endoscopy.Weighted.DiagramLieIndex

/-! # Root comparison on the inverse image of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry Nonstandard CentralProjection Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- A symmetric root vanishes on every fixed cocharacter. In particular
    it lies in a Levi cut out by such cocharacters. -/
theorem DiagramRootChart.RootSymmetric.vanish {j : G.I} (h : R.RootSymmetric j)
    {y : G.Y} (hy : ∀ σ, R.act σ y = y) : G.datum.root' j y = 0 := by
  obtain ⟨σ, hσ⟩ := h
  have he := hσ y
  rw [hy] at he
  omega

/-- Roots on the covering Levi restrict from the ambient group. Its
    image contains the symmetric roots and it receives the barred roots. -/
structure DiagramLeviRoots (R : DiagramRootChart C K S) where
  idx : E.I ↪ G.I
  root : ∀ k y, E.datum.root' k y = G.datum.root' (idx k) (C.e y)
  coroot : ∀ k, C.e (E.datum.coroot k) = G.datum.coroot (idx k)
  symmetric : ∀ j, R.RootSymmetric j → j ∈ Set.range idx
  mate : H.I → E.I
  mate_matches : DiagramFolding C → ∀ j, C.MatchesRoot (mate j) j

/-- The full derived cover is the special case in which every root lifts. -/
def DiagramRootCover.toLevi (c : DiagramRootCover C) (R : DiagramRootChart C K S) :
    DiagramLeviRoots R where
  idx := c.idx.toEmbedding
  root := c.root
  coroot := c.coroot
  symmetric j _ := c.idx.surjective j
  mate := c.mate
  mate_matches := c.mate_matches

instance : Coe (DiagramRootCover C) (DiagramLeviRoots R) := ⟨fun c => c.toLevi R⟩

namespace DiagramLeviRoots

/-- The restriction of an ambient root to the covering lattice determines it. -/
theorem root_ext (C : DiagramAmbient P H G) {j k : G.I}
    (he : ∀ y, G.datum.root' j (C.e y) = G.datum.root' k (C.e y)) : j = k := by
  have h (i : G.I) : G.datum.pairing j i = G.datum.pairing k i := by
    have hm : G.datum.coroot i ∈ LinearMap.range C.e := by
      rw [C.cover]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨y, hy⟩ := hm
    rw [← RootPairing.root'_coroot_eq_pairing, ← RootPairing.root'_coroot_eq_pairing, ← hy, he]
  exact (G.datum.pairing_two_two_iff j k).mp
    ⟨(h k).trans (G.datum.pairing_same k), (h j).symm.trans (G.datum.pairing_same j)⟩

variable (c : DiagramLeviRoots R) (h : DiagramFolding C)

include h in
theorem mate_index (i : A.I) : c.idx (c.mate (C.secondIndex (P.matchRoot i))) = C.barredIndex i := by
  apply root_ext C
  intro y
  obtain ⟨z, rfl⟩ := C.h.surjective y
  rw [← c.root, (c.mate_matches h _).2, C.second]

include c h in
/-- The neutral roots in the Levi are precisely the roots matched to the
    barred group. This uses only injectivity of the map on Levi roots. -/
theorem neutral_iff {ε : D'.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}
    (hc : HasDiagramCentralizerRoots C ε) (hf : HasDiagramFirstRoots C ε s)
    (k : E.I) : T.dualPoint s (ofAdd (E.datum.coroot k)) = 1 ↔ ∃ j, C.MatchesRoot k j := by
  rw [C.dualPoint_apply, c.coroot, h.neutral_iff hc R.norms R.period hf]
  constructor
  · rintro ⟨i, hi⟩
    have he := c.idx.injective ((c.mate_index h i).trans hi)
    exact ⟨_, he ▸ c.mate_matches h (C.secondIndex (P.matchRoot i))⟩
  · rintro ⟨j, hj⟩
    have he := E.datum.coroot.injective (hj.1.trans (c.mate_matches h j).1.symm)
    obtain ⟨b, rfl⟩ := C.secondIndex.surjective j
    obtain ⟨i, rfl⟩ := P.matchRoot.surjective b
    rw [he, c.mate_index h]
    exact ⟨i, rfl⟩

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

include c in
theorem regular (z : K ⊗[ℤ] E.Y) (hr : ToralRegular (diagramToralPoint G K (C.e.baseChange K z))) :
    ToralRegular (diagramToralPoint E K z) := by
  intro k
  rw [c.root_value]
  exact hr _

include c in
theorem symmetric_value {j : G.I} (hj : R.RootSymmetric j) (z : K ⊗[ℤ] E.Y) :
    ∃ k, diagramToralPoint G K (C.e.baseChange K z) (G.datum.root j) =
      diagramToralPoint E K z (E.datum.root k) := by
  obtain ⟨k, rfl⟩ := c.symmetric j hj
  exact ⟨k, (c.root_value _ _).symm⟩

end DiagramLeviRoots
end Langlands.Endoscopy.Weighted
