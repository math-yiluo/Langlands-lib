import Langlands.Endoscopy.Weighted.PlacedDescentCoefficient
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Langlands.Endoscopy.Weighted.DescentCorootAnnihilatorsProof
import Langlands.Endoscopy.Weighted.StandardCorootMatchingProof
import Langlands.Endoscopy.Weighted.CorootCharacterImagesProof
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof
import Langlands.Endoscopy.Weighted.FixedCenterIndicesProof

/-! # The inputs of the descent coefficient from the placed fixed centre diagram -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard FixedCenterCharacters Subgroup

variable {D Dbar E L H A B : BasedDatum.{0,0,0}}
    {Γ : Type*} [Group Γ] [Finite Γ] {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
    {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L} {iH : DualPlacement Dbar H}
    {sE : Γ →* basedAutomorphisms E.datum E.base}
    {sL : Γ →* basedAutomorphisms L.datum L.base}
    {sH : Γ →* basedAutomorphisms H.datum H.base}
    {f : Dbar.Y →+ D.Y} {M : LeviPair ρ}

/-- The conclusion of `PlacedDescentCoefficientStatement`, given the placed fixed
centre equations for `iL` and the annihilator descriptions of the two
intersections in (20). -/
theorem placedDescentCoefficient_of (c : DescentCorootData iE iL iH sE sL sH f M)
    (hL : PlacedFixedCenterStatement iL sL) (hc : DescentCorootAnnihilatorsStatement c) :
    PlacedDescentCoefficientStatement c := by
  intro P hMε hLε hbarLs hτ hT₀ hU hV hbar hfib d hd
  obtain ⟨hinj, hrange, h₁, h₂⟩ := hc
  -- Rewrite the two intersections of `P` as the images of the annihilators.
  have hB : (latticeAnnihilator c.S₁).map (iE.fixedEvaluation sE) = P.B := by
    rw [h₁, FixedCenterDiagram.B, hLε, hT₀, hMε]
  have hA : (latticeAnnihilator c.S₂).map (iE.fixedEvaluation sE) = P.A := by
    rw [h₂, FixedCenterDiagram.A, FixedCenterDiagram.P, hbarLs, hτ, hT₀, hMε]
  have hrange' : (iE.fixedEvaluation sE).range = P.T₀ := by rw [hrange, hT₀, hMε]
  -- The identity component of `Lε` has finite index, by the fixed centre equations.
  have hUL : P.U.relIndex P.Lε ≠ 0 := by
    rw [hU, hLε, hL.2.1]
    exact ((dualNeutralAnnihilator (D := D)) (iL.fixedEquations sL)).2.relIndex_ne_zero
  obtain ⟨-, hUA, hUB, hfA, hfB, hcoef⟩ := fixedCenterIndices _ _ P hV hUL hbar hfib
  obtain ⟨-, -, hJ, hratio⟩ := hcoef d hd
  have hUT : P.U ≤ (iE.fixedEvaluation sE).range := by
    rw [hrange', P.T₀_eq]
    exact le_sup_right
  -- Transport along the injective evaluation.
  have hann₁ : latticeAnnihilator c.S₁ = P.B.comap (iE.fixedEvaluation sE) := by
    rw [← hB, comap_map_eq_self_of_injective hinj]
  have hann₂ : latticeAnnihilator c.S₂ = P.A.comap (iE.fixedEvaluation sE) := by
    rw [← hA, comap_map_eq_self_of_injective hinj]
  have hi₁ : (P.U.comap (iE.fixedEvaluation sE)).relIndex (latticeAnnihilator c.S₁) =
      P.U.relIndex P.B := by
    rw [relIndex_comap, hB]
  have hi₂ : (P.U.comap (iE.fixedEvaluation sE)).relIndex (latticeAnnihilator c.S₂) =
      P.U.relIndex P.A := by
    rw [relIndex_comap, hA]
  refine ⟨?_, ?_, hinj, hrange', hB, hA, map_comap_eq_self hUT, ?_, ?_, ?_, ?_, hi₁, hi₂,
    hJ, ?_⟩
  · obtain ⟨Ω, hΩ, hm⟩ := standardCorootMatching M c.standard
    exact ⟨Ω, ⟨Fintype.ofFinite Ω⟩, hm⟩
  · exact corootCharacterImages M E ((basedAutomorphisms E.datum E.base).subtype.comp sE)
      c.e₁ (iE.characters.comp (f.comp c.e₂)) c.inj₁ c.action₁ c.levi c.pullback
  · rw [hann₁]
    exact comap_mono hUB
  · rw [hann₂]
    exact comap_mono hUA
  · rw [isFiniteRelIndex_comap_iff, hB]
    exact hfB
  · rw [isFiniteRelIndex_comap_iff, hA]
    exact hfA
  · rw [hratio, dualIndexRatio, hi₁, hi₂]
    push_cast
    rfl

/-- The placed diagram supplies the inputs of `DescentCoefficientStatement`:
the matching, the injection of the projected lattices, the transported finite
indices and the coefficient ratio `dualIndexRatio`. -/
theorem placedDescentCoefficient (c : DescentCorootData iE iL iH sE sL sH f M) :
    PlacedDescentCoefficientStatement c :=
  placedDescentCoefficient_of c (placedFixedCenter iL sL) (descentCorootAnnihilators c)

end Langlands.Endoscopy.Weighted
