import Langlands.Representation.Aubert.General.RationalInductionK0Assembly
import Langlands.Representation.Aubert.General.RationalGeometricK0Expansion
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof

/-! # Aubert duality commutes with standard-Levi induction on rational points

The first equation of Aubert's Theorem 1.7(2), `D_G ∘ i_J = i_J ∘ D_(L_J)`,
for the actual standard families of the rational points of a connected
reductive group over a nonarchimedean local field.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert duality commutes with normalized induction from every standard Levi
on the exact finite-length Grothendieck groups. The assembly
`rationalInductionCompatibility_of_expansion_and_inducedWeyl` is applied to the
geometric-lemma expansion `rationalGeometricK0Expansion` and the Weyl
conjugacy of normalized induction `rationalInducedK0WeylConjugacy`. -/
theorem rationalInductionCompatibility :
    RationalInductionCompatibilityStatement.{u, v} :=
  rationalInductionCompatibility_of_expansion_and_inducedWeyl.{u, v}
    ⟨rationalGeometricK0Expansion.{u, v}, rationalInducedK0WeylConjugacy.{u, v}⟩

end Langlands.Aubert.General.RationalPointFamily
