import Langlands.Endoscopy.Tempered.PrincipalCycleMatchStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d

/-- A single principal transfer of the pulled-back test is a match with one term. -/
theorem principalMatch_total {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {H : Type e} [Group H] [TopologicalSpace H] (α : H ≃ₜ* (D.gl x).glGroup.X)
    (hT : ∀ φ : SchwartzBruhat (D.gl x).glGroup.X,
      ∃ h, (D.gl x).matching (D.gl x).principal φ h)
    (f : SchwartzBruhat H) : ∃ z, PrincipalMatch D x α f z := by
  obtain ⟨h, hh⟩ := hT (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
  exact ⟨B.S.connectedValue (B.P x) (B.packet x) h, 1, fun _ => 1,
    fun _ => Hecke.TestFunction.pullback α.symm.toHomeomorph f, fun _ => h,
    fun _ => hh, by simp, by simp⟩

theorem principalCycleMatch : PrincipalCycleMatchStatement.{u,v,w,i,g,r,o,a,e,l,b,d} := by
  intro hP hC W _ _ K B D G M hlow x n hn hdeg htemp hT F _ E _ _ _ _ _ _ _ _ _ _ σ hσ μ _ α
    hμ hα V _ _ Y _ _ π ha eπ I q hq U χ Ω T hΩ hext m η hη
  obtain ⟨A, hAq, hAℓ, hAmatch⟩ :=
    hP B D G M hlow x n hn hdeg htemp σ hσ μ α hμ hα π ha eπ I q hq U χ Ω T hΩ hext
  have htot : ∀ f, ∃ z, PrincipalMatch D x α f z := principalMatch_total D x α hT
  obtain ⟨A', hA'1, -, -, hA'4⟩ := hC μ π ha (glTwist σ n hσ) A m η hη
  obtain ⟨hct, hcm⟩ := hA'4 (PrincipalMatch D x α) htot hAmatch
  exact ⟨A, hAq, hAℓ, htot, hAmatch, A', hA'1, hct, hcm⟩

end Langlands.Endoscopy.Tempered
