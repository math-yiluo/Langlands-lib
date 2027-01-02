import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.GroupScheme.RelativeIdentityComponentStatements
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Neutral transfer at zero Lie colength -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
universe u

/-- A generically invertible map on the neutral models is invertible if the
map on the full models has Lie colength zero. -/
def NeutralTransferIsoStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (G H M N : GroupScheme (Spec (.of R)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsAffineHom M.X.hom] [IsAffineHom N.X.hom] [GeometricallyConnected N.X.hom]
    (j : M ⟶ G) (l : N ⟶ H) (f : G ⟶ H) (g : M ⟶ N),
    IsRelativeIdentityComponent G j → IsRelativeIdentityComponent H l →
    g ≫ l = j ≫ f → IsIso ((baseChange (Spec.algebraMap R K)).map g) →
    Loop.lieColength f = 0 → IsIso g

end Langlands.Ngo
