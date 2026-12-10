import Langlands.Representation.RealReductive.GlobalizationUniqueness

/-!
# Proof of `UnitaryGlobalizationStatement`

Harish-Chandra's unitary globalization theorem for a linear real reductive group: existence is
`UnitaryCompletion.exists_isUnitaryGlobalization` and uniqueness is `exists_unitary_intertwiner`.
The finite generation hypothesis of the statement is not used.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Harish-Chandra's unitary globalization theorem** (Wallach 1988, Lemma 6.A.4.1 and
Theorem 6.A.4.2; Harish-Chandra 1953, Theorems 8 and 9). An admissible `(𝔤_ℂ, K)`-module with a
positive definite `K`-invariant Hermitian form that is skew under `𝔤` has a unitary globalization,
unique up to a unitary `G`-isomorphism compatible with the embeddings. -/
theorem unitaryGlobalization : UnitaryGlobalizationStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R V _ _ ρ π hGK hadm _ b hb
  exact ⟨UnitaryCompletion.exists_isUnitaryGlobalization b hGK hadm hb,
    fun H₁ H₂ e₁ e₂ h₁ h₂ => exists_unitary_intertwiner hGK hadm hb H₁ H₂ e₁ e₂ h₁ h₂⟩

end Langlands.RealReductive
