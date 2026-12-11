import Langlands.Algebra.EnvelopingRightDerivative
import Langlands.Representation.Archimedean.Kostant.OrderedMonomials

/-! # The PBW filtration for two complementary Lie subalgebras -/

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

universe u

/-- In the PBW filtration associated with complementary subalgebras, the piece
of degree `d` is spanned by the words consisting of a word in the first
subalgebra followed by a word in the second, with total length at most `d`. -/
def ComplementaryPBWFiltrationStatement : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (Q B : LieSubalgebra ℂ L), IsCompl Q.toSubmodule B.toSubmodule →
    ∀ d : ℕ, degreeFiltration ℂ L d =
      Submodule.span ℂ {z | ∃ (q : List Q) (b : List B), q.length + b.length ≤ d ∧
        z = word ℂ L (q.map Subtype.val) * word ℂ L (b.map Subtype.val)}

end Langlands.Algebra.UniversalEnveloping
