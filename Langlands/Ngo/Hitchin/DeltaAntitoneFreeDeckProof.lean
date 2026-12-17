import Langlands.AbelianScheme.ChevalleyRankSemicontinuityProof
import Langlands.Ngo.Hitchin.DeltaFreeDeckProof
import Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof

/-! # Upper semicontinuity and decrease of the defect for a free deck action -/

universe u v w z

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

open DeltaSemicontinuityReductionProof

/-- Ngô 5.6.2 and 5.6.5 for a free deck action and invertible Weyl group order. -/
theorem deltaAntitoneOnStrataFreeDeck :
    DeltaAntitoneOnStrataFreeDeckStatement.{u,v,w,z} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ Wₛ _ _ ρ hπ a x W _ _ D _ _ φ P _ _ F L _ _ _ κ hW hD
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro U Δ δ E n hE hn
  obtain ⟨he, hs⟩ := deltaConstantOnStrataFreeDeck k X hX A T C π rs Wₛ ρ hπ a x W D φ P F L κ hW hD
  have hc : ∀ m, IsClosed {y | m ≤ δ y} := by
    apply isClosed_le_of_rank_add E hE chevalleyRankSemicontinuity δ n
    intro K _ _ s r t h
    have eq := hn K s r t h
    rw [← deltaAtPoint_closedPoint Δ he K (s ≫ forgetToRegular X rs a π x)] at eq
    exact eq
  refine ⟨fun m => ⟨hc m, isLocallyClosed_eq_of_isClosed_le δ hc m⟩, ?_⟩
  intro N p M hM S
  choose d hd using hs N p M hM S
  have h (y) : δ y = d (S.strata.label y) := hd _ y rfl
  exact ⟨d, antitone_of_isClosed_le S.strata δ hc d h, h⟩

end Langlands.Ngo.Hitchin
