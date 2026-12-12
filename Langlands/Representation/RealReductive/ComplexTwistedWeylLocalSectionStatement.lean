import Langlands.Representation.RealReductive.TwistedWeylTorus

/-! # Smooth local parameters for twisted conjugation -/

namespace Langlands.RealReductive

open Filter Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

/-- Near a unitary element with regular square, twisted conjugation for the compact
involution admits a parameter in any prescribed neighborhood of the identity in its
compact centralizer. The parameter is given locally by a smooth map of matrices. -/
def ComplexTwistedWeylLocalSectionStatement (n : ℕ) : Prop :=
  ∀ (a : ComplexGroup n), a ∈ (compactInvolution n).unitary →
    ClozelRealPlace.IsRegular (a * a) →
    ∀ U : Set (squareTorus a), U ∈ 𝓝 1 →
      ∃ p : MatrixAlgebra n → MatrixAlgebra n,
        p a.val = 1 ∧ ContDiffAt ℝ ∞ p a.val ∧
        ∀ᶠ g : ComplexGroup n in 𝓝 a,
          ∃ t : squareTorus a, t ∈ U ∧ t.val.val = p g.val ∧
            IsTwistedConjugate ⊤ (compactInvolution n).inverseUnits (t.val * a) g

end Langlands.RealReductive
