import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism

/-! # Proof: KP Theorem 13.5.1 (1) for the constructed data from the supplied-data theorem

The theorem `minimalCongruentMoyPrasadIsomorphismReduction` proves
`MinimalCongruentMoyPrasadIsomorphismReductionStatement`: it applies the supplied-data
`MoyPrasadIsomorphismStatement` to the minimal congruent centralizer filtration and to the
constructed `LieFiltrationData`, and identifies the lattices of its conclusion with
`𝔤_{x,r} = Lie(𝒢_{x,r})` by `MoyPrasadLieSpanStatement`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal ValuativeRel

namespace Langlands.Geometry.Building

/-- Each of the three alternatives of KP §13.5 for `r ≤ s` gives `s ≤ 2r`; under the second,
`s ≤ r₀ + 2n ≤ 2(r₀ + n)`. -/
theorem MoyPrasadAlternative.le_two_mul {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {r s : ℝ≥0}
    (halt : MoyPrasadAlternative F G r s) : s ≤ 2 * r := by
  rcases halt with ⟨-, h⟩ | ⟨r₀, n, -, -, hreq, h⟩ | ⟨h, -⟩
  · exact h
  · rw [← NNReal.coe_le_coe] at h ⊢
    rw [hreq]
    push_cast at h ⊢
    linarith [r₀.coe_nonneg]
  · exact h

/-- **Reduction of KP Theorem 13.5.1 (1) for the constructed data.** The supplied-data theorem
`MoyPrasadIsomorphismStatement`, applied to the minimal congruent centralizer filtration
`P.minimalCongruentCentralizerFiltration h` and to `P.lieFiltrationData hZ hU hOrder hP`, with the
centralizer and root-block components as its two isomorphism hypotheses, gives
`P_{x,r}/P_{x,s} ≅ 𝔤_{x,r}/𝔤_{x,s}` after `MoyPrasadLieSpanStatement` identifies its lattices
with `𝔤_{x,r}` and `𝔤_{x,s}`. -/
theorem minimalCongruentMoyPrasadIsomorphismReduction :
    MinimalCongruentMoyPrasadIsomorphismReductionStatement.{u} := by
  intro hIso hAxioms hDouble hSpan hCentralizer hRoot hZ hU hOrder
    F _ _ _ _ G _ P hG hP h x r s hr hrs halt
  rw [hSpan F G P hG hZ hU hOrder hP h x r, hSpan F G P hG hZ hU hOrder hP h x s]
  exact hIso F G P (P.minimalCongruentCentralizerFiltration h)
    (P.lieFiltrationData hZ hU hOrder hP) hP (hAxioms F G P hP h) (hDouble F G P hP h)
    x r s hr hrs halt (hCentralizer F G P hZ r s hr hrs halt)
    (fun α hα => hRoot F G P hZ hU hOrder hP x α hα r s hr hrs (Or.inr halt.le_two_mul))

end Langlands.Geometry.Building
