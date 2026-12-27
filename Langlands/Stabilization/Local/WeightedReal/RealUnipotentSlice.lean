import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Reductive.Basic

/-! # A finite orbit cover of a real unipotent slice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A unipotent slice through `z` preserved by the adjoint action at `z`
meets only finitely many real twisted classes. -/
def RealUnipotentSliceStatement
    {G U : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom U.X.hom]
    (θ : G ≅ G) (z : rationalPoints G) (i : U ⟶ G) (α : U ≅ U) : Prop :=
  IsConnectedReductive G → IsUnipotent U →
  α.hom ≫ i = i ≫ (adjointAt θ z).hom →
  ∃ (Z : Type) (_ : Fintype Z) (v : Z → rationalPoints U),
    ∀ u : rationalPoints U, ∃ l, rationalPoints.map i u * z ∈
      Set.range fun g => (rationalTwist θ).conj g (rationalPoints.map i (v l) * z)

#check RealUnipotentSliceStatement

end Langlands.Stabilization.Local.WeightedReal
