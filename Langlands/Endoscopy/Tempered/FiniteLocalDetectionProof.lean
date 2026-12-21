import Langlands.Endoscopy.Tempered.FiniteCoverProof
import Langlands.Endoscopy.Tempered.FiniteInsideProof

/-! # Detection for the finite-place normalized table operator -/

namespace Langlands.Endoscopy.Tempered
open FiniteLocal

universe u v w i g r o a j l t

/-- Assemble the two parabolic geometries at a finite place. -/
theorem finiteLocalDetection : FiniteLocalDetectionStatement.{u,v,w,i,g,r,o,a,j,l,t} := by
  intro P _ _ _ _ _ _ _ _ _ _ hc h
  rcases h with hC | hI
  · obtain ⟨C⟩ := hC
    exact Or.inl (coverResult P hc C)
  · obtain ⟨I⟩ := hI
    exact Or.inr (insideResult P hc I)

end Langlands.Endoscopy.Tempered
