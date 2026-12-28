import Langlands.Stabilization.Global.HeckeNonzero

/-! # Separation at the identity for ordinary endoscopic targets -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global

namespace Langlands.Stabilization.Global

/-- Real multipliers of the symmetric Hecke space distinguish the identity
on a connected reductive target with trivial central subgroup. The local
symmetry can be trivial or involutive, independently at each place. -/
def HeckeSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : HeckeData.Symmetries F G),
    IsConnectedReductive G → D.X = ⊥ → (∀ x, D.θ x = x) →
    (∀ v, Function.Involutive (σ v)) → D.SeparatesIdentity σ

end Langlands.Stabilization.Global
