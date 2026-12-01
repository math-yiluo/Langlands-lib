import Langlands.AbelianScheme.Basic
import Langlands.GroupScheme.KernelProductChartGeometry

/-! # Finite products of abelian schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

variable {S : Scheme.{u}} {I : Type u} [Finite I] (A : I → AbelianScheme S)

/-- A finite product of commutative group schemes is commutative. -/
theorem isCommMonObj_pi (G : I → GroupScheme S) [∀ i, IsCommMonObj (G i).X] :
    IsCommMonObj (GroupScheme.pi G).X :=
  (isCommMonObj_iff_isMulCommutative _).2 fun T =>
    { is_comm := ⟨fun x y => (piPointsEquiv G T).injective (by
        rw [map_mul, map_mul]
        funext i
        exact mul_comm _ _)⟩ }

set_option backward.isDefEq.respectTransparency false in
/-- The product of a finite family of abelian schemes over the base, with the product group
law: the categorical product of the group objects over the base. The empty product is the
trivial abelian scheme. -/
def pi : AbelianScheme S where
  toGrp := GroupScheme.pi fun i => (A i).toGrp
  comm := isCommMonObj_pi fun i => (A i).toGrp
  smooth := (smooth_geometricallyConnected_pi (fun i => (A i).toGrp)
    fun i => ⟨(A i).smooth, (A i).geometricallyConnected⟩).1
  proper := prop_pi_hom @IsProper (fun i => (A i).toGrp) fun i => (A i).proper
  geometricallyConnected := (smooth_geometricallyConnected_pi (fun i => (A i).toGrp)
    fun i => ⟨(A i).smooth, (A i).geometricallyConnected⟩).2

theorem pi_toGrp : (pi A).toGrp = GroupScheme.pi fun i => (A i).toGrp := rfl

end Langlands.AbelianScheme
