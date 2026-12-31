import Langlands.Ngo.Support.PushGermTransport
import Langlands.Ngo.Support.StrictLisseTransport

/-! # A common specialization isomorphism for lisse modules -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

/-- The same geometric specialization works for every locally free
coefficient module of finite rank. -/
def LisseSpecializationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [IsLocallyNoetherian X] (s t : X), s ⤳ t →
    ∃ (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α ∧
      ∀ M : Modules ℓ X, ProEtale.IsLocallyFree (coeff ℓ X) M →
        Function.Bijective (α.app M)

end Langlands.Ngo.Support
