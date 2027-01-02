import Langlands.Endoscopy.MW.LatticeNorm
import Langlands.Endoscopy.MW.PinnedWeylProof

/-! # The norm chart and the integral root criterion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor PinnedWeyl RootCentre
universe u

/-- Identify the torus morphism in the chart and apply the reflection and root tests. -/
theorem latticeNorm : LatticeNormStatement.{u} := by
  intro k _ _ _ G H _ _ α
  constructor
  · intro P Q L
    have hs := (torusQuotient P.torus Q.torus P.isSplitTorus Q.isSplitTorus
      L.a.torusIso L.f L.invariants).exists.choose_spec
    have hp : characterLattice.comapHom (CommGroupScheme.groupHom L.chart.ξ) = L.f :=
      AddMonoidHom.ext hs.1
    refine ⟨fun ξ => ⟨fun h => h ▸ hp, fun h => ?_⟩, hs.2.1, fun hw => ?_⟩
    · apply Q.isSplitTorus.hom_ext_of_characters
      exact fun χ => DFunLike.congr_fun (h.trans hp.symm) χ
    · apply (pinnedWeyl (G := G) (H := H)).2.2 L.chart
      rw [hp]
      exact hw
  · intro β N hr χ hχ
    rw [← N.Q.isRootDatum.2.1] at hχ
    obtain ⟨j, rfl⟩ := hχ
    obtain ⟨i, hi⟩ := hr j
    have hm : orbitRoot N i ∈ Submodule.span ℤ (roots N.P.inclusion) := by
      apply Submodule.sum_mem
      intro l _
      apply Submodule.subset_span
      rw [← N.P.isRootDatum.2.1]
      exact ⟨l, rfl⟩
    change N.ξ ≫ N.Q.rootDatum.root j ∈ Submodule.span ℤ (roots N.P.inclusion)
    rcases hi with h | h
    · rwa [h]
    · rw [h]
      exact Submodule.smul_mem _ _ hm

end Langlands.Endoscopy.MW
