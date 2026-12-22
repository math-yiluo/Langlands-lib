import Langlands.Stabilization.Singular.GeometricTwist
import Langlands.Stabilization.Singular.TensorAction
import Langlands.Stabilization.Singular.GeometricProduct

/-! # Locally constant lifts of the inner discrepancy -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Elliptic TensorGaloisPoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- For an inner identification one can choose conjugators in the derived group
locally constantly, simultaneously for all tensor product test algebras. -/
def DiscrepancyLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (J G D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ G),
    IsConnectedReductive J → IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ e : InnerIdentification J G,
    ∃ u : Gal(AlgebraicClosure F/F) → Lie.AffinePoints D (AlgebraicClosure F),
      IsLocallyConstant u ∧ ∀ (σ : Gal(AlgebraicClosure F/F))
        (A : Type) [CommRing A] [Algebra F A] (t : Lie.AffinePoints J (AlgebraicClosure F ⊗[F] A)),
        let a := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft :
            AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] A)).op
        let g := Lie.affineMap G (Algebra.TensorProduct.includeLeft :
          AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] A) (u σ ≫ d.hom.hom)
        conjugate F (AlgebraicClosure F) A G σ (e.ψ.toFun a t) =
          g * e.ψ.toFun a (conjugate F (AlgebraicClosure F) A J σ t) * g⁻¹

end Langlands.Stabilization.Singular
