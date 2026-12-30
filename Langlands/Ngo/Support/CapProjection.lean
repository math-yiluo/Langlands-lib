import Langlands.Ngo.Nonstandard.CapProductModel
import Langlands.Ngo.Nonstandard.RadicalCoordinates

/-! # Matching the product generators to a polarized quotient -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

/-- Suppose that the proper group maps isomorphically onto the quotient by the
radical on degree minus one homology. For each exterior generator it suffices
to realize the stalk action by some class from this group. The classes can
then be chosen linearly and the quotient coordinates adjusted to match. -/
def CapProjectionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (H A : Db ℓ X) (c : H ⊗ A ⟶ A) (x : X)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H))
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module.Finite (PadicAlgCl ℓ) V],
    let F := PadicAlgCl ℓ
    let T := (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H)
    let R := ExteriorAlgebra F V
    let M := stalkTotal ℓ A x
    ∀ (p : T →ₗ[F] V) (j : V →ₗ[F] T), IsRadicalProjection ω x p →
      Function.Bijective (p.comp j) →
    ∀ [Module R M] [IsScalarTower F R M] [Module.Free R M],
      IsCapProduct ℓ A x V →
      (∀ v : V, ∃ w : V, ∀ z : M, derivedCap c x (j w) z = ExteriorAlgebra.ι F v • z) →
      ∃ (q : T →ₗ[F] V) (e : V ≃ₗ[F] V),
        IsRadicalProjection ω x q ∧ HasCapProductModel c x q ∧
        (∀ v, q (j (e v)) = v) ∧
        ∀ v (z : M), derivedCap c x (j (e v)) z = ExteriorAlgebra.ι F v • z

end Langlands.Ngo.Support
