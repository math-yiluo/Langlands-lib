import Langlands.GroupScheme.Commutative.MultiplicativePartExistence
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.SubgroupFunctor

/-! # Subgroups and fpqc quotients of commutative group schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section Commutativity

variable {S : Scheme.{u}}

/-- A group scheme with a monomorphism into a commutative group scheme is commutative. -/
theorem isCommMonObj_of_mono {G H : GroupScheme S} [IsCommMonObj G.X] (i : H ⟶ G)
    [Mono i.hom.hom] : IsCommMonObj H.X where
  mul_comm := by
    apply (cancel_mono i.hom.hom).mp
    rw [Category.assoc, IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm]

/-- The target of an fpqc homomorphism from a commutative group scheme is commutative. -/
theorem isCommMonObj_of_fpqc {G Q : GroupScheme S} [IsCommMonObj G.X] (q : G ⟶ Q)
    [QuasiCompact q.hom.hom.left] [Flat q.hom.hom.left] [Surjective q.hom.hom.left] :
    IsCommMonObj Q.X where
  mul_comm := by
    have := FpqcHomDescent.epi_tensorHom q
    apply (cancel_epi (q.hom.hom ⊗ₘ q.hom.hom)).mp
    rw [BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
      ← Category.assoc, IsCommMonObj.mul_comm]

end Commutativity

end Langlands.GroupScheme
