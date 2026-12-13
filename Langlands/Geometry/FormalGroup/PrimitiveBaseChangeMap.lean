import Langlands.Geometry.FormalGroup.PrimitiveBaseChangeCoordinates
import Langlands.Geometry.FormalGroup.PrimitiveBaseChangeTensor
import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The linear comparison for primitive Witt covectors of a finite group scheme -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates

section Lift

variable {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

private def extendLinear (f : M →ₛₗ[algebraMap R S] N) : S ⊗[R] M →ₗ[S] N :=
  letI : Module R N := Module.compHom N (algebraMap R S)
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : M →ₗ[R] N := { toFun := f, map_add' := map_add f, map_smul' := map_smulₛₗ f }
  g.liftBaseChange S

private theorem extendLinear_one_tmul (f : M →ₛₗ[algebraMap R S] N) (x : M) :
    extendLinear f (1 ⊗ₜ[R] x) = f x := by
  change (1 : S) • f x = f x
  exact one_smul S _

end Lift

variable (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K]
  [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p] [Algebra k K]

local notation "W" => WittVector p k
local notation "PG" => FinitePGroupScheme p k

attribute [local instance] coordinateCharP

private local instance wittAlgebra : Algebra W (WittVector p K) :=
  (WittVector.map (algebraMap k K)).toAlgebra

private local instance tensorChar (T : PG) : CharP (K ⊗[k] hopfAlgebra T.G.toGrp) p :=
  bialgebraCharP p K _

/-- Extend the primitive covectors, identify the resulting coordinates with the
coordinates of the pullback, and extend linearly over the larger Witt ring. -/
def primitiveBaseChangeMap (T : PG) :
    (WittVector p K ⊗[W] ↥(ofGroupScheme p k T.G)) →ₗ[WittVector p K]
      ↥(ofGroupScheme p K (T.baseChange K).G) :=
  extendLinear ((map p K (primitiveCoordinateEquiv p k K T).toBialgHom).comp
    (primitiveTensorMap p k K (hopfAlgebra T.G.toGrp)))

theorem primitiveBaseChangeMap_one_tmul_coeff (T : PG) (x : ofGroupScheme p k T.G) (j : ℕ) :
    (primitiveBaseChangeMap p k K T (1 ⊗ₜ[W] x)).val.coeff j =
      primitiveCoordinateEquiv p k K T (1 ⊗ₜ[k] x.val.coeff j) := by
  rw [primitiveBaseChangeMap, extendLinear_one_tmul]
  rfl

end Langlands.DieudonneCovectors
