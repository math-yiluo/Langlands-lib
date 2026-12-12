import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Regular

/-! # Regularity of unitary matrices of signature `(n - 1, 1)` -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

/-- On the separable locus the Weyl discriminant is nonzero and the centralizer
in the zero group is compact exactly for spectrum on the unit circle. -/
def ClozelNoncompactRegularityStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ γ : (noncompactInvolution n).unitary,
    ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
    (clozelNoncompactUnitary n).IsRegular γ ∧
      ((clozelNoncompactUnitary n).IsEllipticRegular γ ↔
        ClozelRealPlace.IsElliptic (γ : ComplexGroup n))

end Langlands.RealReductive.Bridge
