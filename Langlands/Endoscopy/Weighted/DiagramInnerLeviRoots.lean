import Langlands.Endoscopy.Weighted.DiagramInnerCoordinates
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedCommonMatch
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieAmbient
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieTorusLift

/-! # Roots of the inner covering Levi in matched coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramInnerData

open _root_.AlgebraicGeometry Nonstandard CentralProjection

variable {F K L : Type} [Field F] [Field K] [Algebra F K] [NormedField L] [Algebra F L]
  {m a h b g p : DiagramPinned F K} {X : DiagramLieData m a h b g} (I : DiagramInnerData X p)
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (R : DiagramRootChart I.lattice L S)

/-- The barred roots match the roots selected by the inner identification. -/
theorem matches_index (j : h.datum.I) : I.lattice.MatchesRoot (I.index j) j := by
  refine ⟨(I.coroots j).symm, fun y => ?_⟩
  have he := I.pairing (p.datum.datum.root (I.index j)) y
  rw [I.roots] at he
  exact he.symm

/-- The covering Levi contains all symmetric roots as soon as it contains
    the centralizer of the split part of the matching torus. -/
def leviRoots
    (coroot : ∀ k, I.lattice.e (p.datum.datum.coroot k) = g.datum.datum.coroot (I.ambient k))
    (centralizer : ∀ j, (∀ y, (∀ σ, R.act σ y = y) → g.datum.datum.root' j y = 0) →
      j ∈ Set.range I.ambient) : DiagramLeviRoots R where
  idx := I.ambient
  root k y := by
    obtain ⟨z, rfl⟩ := I.inner.surjective y
    change _ = g.datum.datum.root' _ (X.C.e (I.inner.symm (I.inner z)))
    rw [LinearEquiv.symm_apply_apply]
    exact I.ambientRoot k z
  coroot := coroot
  symmetric j hj := centralizer j fun _ hy => hj.vanish hy
  mate := I.index
  mate_matches _ := I.matches_index

end Langlands.Endoscopy.Weighted.DiagramInnerData
