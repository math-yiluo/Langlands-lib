import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Properness of twisted conjugation over compact sets of `θ`-regular points of `U(n)`

For `GL_n(ℂ)` and the involution `θ(g) = σ(g)⁻¹` of a Hermitian form `σ(X) = J X* J`, the
map `(x, t) ↦ x⁻¹ t θ(x)` is proper on `GL_n(ℂ) × C` for every compact set `C` of points of
`U(n)` with regular semisimple norm, and the union of the twisted classes of the points of
`C` is closed. For `θ = 1` this is Harish-Chandra's compactness lemma at a compact Cartan
subgroup; it is a geometric input of the computation of the twisted orbital integrals of
Lefschetz functions.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula

set_option autoImplicit false

/-- **Properness of twisted conjugation.** Let `σ(X) = J X* J` with `J` Hermitian,
`θ(g) = σ(g)⁻¹` (`σ.inverseUnits`) and `N t = t θ(t)` (`σ.twistedNorm t`). Let `C ⊆ U(n)` be
compact with `N t` regular semisimple for every `t ∈ C`. Then for every compact
`Q ⊆ GL_n(ℂ)` the set `{(x, t) ∈ GL_n(ℂ) × C | x⁻¹ t θ(x) ∈ Q}` is compact, and the union
of the twisted classes `{x⁻¹ t θ(x) | x ∈ GL_n(ℂ)}` of the points `t ∈ C` is closed. -/
def TwistedOrbitProperStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ C : Set (ComplexGroup n), IsCompact C →
    C ⊆ ((compactInvolution n).unitary : Set (ComplexGroup n)) →
    (∀ t ∈ C, ClozelRealPlace.IsRegular (σ.twistedNorm t)) →
    (∀ Q : Set (ComplexGroup n), IsCompact Q →
      IsCompact {p : ComplexGroup n × ComplexGroup n |
        p.2 ∈ C ∧ p.1⁻¹ * p.2 * σ.inverseUnits p.1 ∈ Q}) ∧
    IsClosed (⋃ t ∈ C, twistedClass ⊤ σ.inverseUnits t)

end Langlands.RealReductive
