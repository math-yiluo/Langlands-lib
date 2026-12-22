import Langlands.Ngo.Support.SupportEstimate
import Langlands.Geometry.Perverse.SeparatedDirectImage

/-! # Upper degree bound for the proper direct image and its pullbacks -/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

/-- The ordinary upper bound in the support argument for the direct image
of the unshifted unit, including after passage to the geometric base. -/
def ProperCeilingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (M S : Over (Spec (.of k)))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (f : M ⟶ S) [IsProper f.left] (r : PushStable ℓ f.left) (d : ℕ),
    (∀ x : S.left, topologicalKrullDim (f.left.fiber x) ≤ (d : ℕ∞)) →
    let A := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    OrdinaryCeiling ℓ A d ∧
      ∀ (T : Scheme.{u}) (b : T ⟶ S.left), OrdinaryCeiling ℓ ((pull ℓ b).obj A) d

end Langlands.Ngo.Support
