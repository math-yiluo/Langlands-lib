import Langlands.GroupScheme.Lie.CounitDerivationBracket
import Mathlib.Algebra.Lie.Sl2

/-! # Weight scaling in convolution coordinates -/

namespace Langlands.Endoscopy.LieTrace
open GroupScheme.Lie WithConv
universe u v

/-- An infinitesimal triple in the Lie algebra of counit derivations gives
characters with the prescribed commutation rule on each integral weight. -/
def Sl2CharacterStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Bialgebra k B]
    {h z f : counitDerivationLie k B k}, IsSl2Triple h z f → ∀ t : kˣ,
    ∃ χ : B →ₐ[k] k, ∀ (x : counitDerivationLie k B k) (m : ℤ), ⁅h, x⁆ = (m : k) • x →
      toConv χ.toLinearMap * x.val = (t.val ^ m) • (x.val * toConv χ.toLinearMap)

end Langlands.Endoscopy.LieTrace
