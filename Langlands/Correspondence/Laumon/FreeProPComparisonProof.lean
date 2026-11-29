import Langlands.Correspondence.Laumon.FreeProPMaps

/-!
# Free pro-`p` groups: the comparison statement

Proof of `FreeProPComparisonStatement` (Katz 1986, (2.3.7) and (2.3.8.1)–(2.3.8.2),
pp. 96–97), assembled from its three parts: freeness of the maximal pro-`p` quotient under
vanishing of `H²(G, 𝔽_p)`, descent of continuous `𝔽_p`-characters to the maximal pro-`p`
quotient, and the detection of surjective and bijective homomorphisms of free pro-`p` groups
by characters.
-/

namespace Langlands.Henniart.Laumon

universe u

/-- **Free pro-`p` groups** (Katz 1986, (2.3.7) and (2.3.8.1)–(2.3.8.2), pp. 96–97). -/
theorem freeProPComparison : FreeProPComparisonStatement.{u} := by
  intro p _
  refine ⟨fun G _ _ _ _ _ _ hH2 => ?_, fun G _ _ _ _ _ _ ψ => ?_,
    fun G₁ G₂ _ _ _ _ _ _ φ h₁ h₂ => freeProP_bijective_iff_and_surjective_iff φ h₁ h₂⟩
  · have := hH2
    exact isFreeProPGroup_maximalProPQuotient
  · refine existsUnique_continuousMonoidHom_maximalProPQuotient (IsPGroup.of_card (n := 1) ?_) ψ
    rw [pow_one, Langlands.ProP.nat_card_multiplicative_zmod]

end Langlands.Henniart.Laumon
