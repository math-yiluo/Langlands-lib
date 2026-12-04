import Langlands.BaseChange.CyclicInductionGaloisRegularLiftStatement

/-!
# Henniart–Herb, Theorem 5.6, from the parabolic lift and the irreducibility step

`CyclicInductionGaloisRegularLiftStatement` (Henniart–Herb, Theorem 5.6) follows from
`CyclicInductionParabolicLiftStatement` (HH 4.6, Proposition, with Henniart–Lemaire 3.7) and
`CyclicInductionGaloisRegularIrreducibilityStatement` (the irreducibility step of the proof of
HH 5.6), as in the source: the irreducibility step makes `π₁ × ⋯ × π_r` irreducible and generic,
and the parabolic lift then applies. The two inputs are premises of the reduction, not theorems
of this module. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- The parabolic lift and the irreducibility step imply Henniart–Herb, Theorem 5.6, at the same
universe levels. -/
def CyclicInductionGaloisRegularLiftReductionStatement : Prop :=
  CyclicInductionParabolicLiftStatement.{u, v, uV, uW} →
  CyclicInductionGaloisRegularIrreducibilityStatement.{u, v, uV, uW} →
  CyclicInductionGaloisRegularLiftStatement.{u, v, uV, uW}

/-- Henniart–Herb's proof of Theorem 5.6: the irreducibility step gives the irreducibility and
genericity of `π₁ × ⋯ × π_r`, and the parabolic lift gives the character identity. -/
theorem cyclicInductionGaloisRegularLift_of_parabolicLift :
    CyclicInductionGaloisRegularLiftReductionStatement.{u, v, uV, uW} := by
  intro hP hI F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B e he hpar h
    hh W _ _ τ hτ V _ _ π hπ A c hτsq hπirr hlift hτirr hreg
  obtain ⟨hirr, hgen⟩ := hI F E σ₀ d m hcyc hm κ hκ hker b B e he hpar W τ hτ V π hπ A c hτsq
    hπirr hlift hreg
  exact ⟨hirr, hgen, hP F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B e he hpar h hh W τ hτ V π
    hπ A c (fun a => (hτsq a).1) hπirr hlift hτirr hirr⟩

end Langlands.BaseChange
