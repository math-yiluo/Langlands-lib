import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Toral kernel and the effect of the positive Borel on the cokernel -/

universe u
open AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- At a regular toral vector, the kernel is the toral Lie algebra.
A Borel translate of a toral vector has the same image in the cokernel. -/
def DiscToralKernelStatement : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (ξ : lieKernel p.torus.toGrp E)
      (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] E),
      IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
      let F := LieAlgebra.ad E _ (toralVector p ξ)
      Module.finrank E (LinearMap.ker F) = Module.finrank ℤ (characterLattice p.torus) ∧
      (∀ z, F z = 0 ↔ ∃ η, toralVector p η = z) ∧
      ∀ v : Lie.AffinePoints G E, v ∈ (Dynamic.parabolic p.positiveGm).carrier _ →
        ∀ η : lieKernel p.torus.toGrp E,
          adjoint G E v (toralVector p η) - toralVector p η ∈ LinearMap.range F

end Langlands.Ngo.Local
