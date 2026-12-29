import Langlands.Stabilization.Global.HeckeCorrelation
import Langlands.Stabilization.Global.HeckeSphericalTensor

/-! # Simultaneous local products from ordinary adelic tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global

namespace Langlands.Stabilization.Global

universe z

/-- At a place in the product datum the translated correlation belongs
to the local test space and realizes the same product for every unitary
test action with the specified Haar measure. -/
def HeckeLocalProductsStatement : Prop :=
  HeckeCorrelationStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (_ : D.ProductAt σ S), IsConnectedReductive G → D.X = ⊥ → (∀ x, D.θ x = x) →
    (∀ v x, σ v x = x) → ∀ (v : S) (M : HaarData (PlaceGroupPoints F G v.val))
      (p : D.localTests σ v.val) (g : PlaceGroupPoints F G v.val),
    ∃ q : D.localTests σ v.val, q.val = M.correlation p.val g ∧
      ∀ R : TestAction.{z} M (D.localTests σ v.val), R.PreservesInner →
        R.act q = R.act p ∘L R.π g ∘L (R.act p).adjoint

end Langlands.Stabilization.Global
