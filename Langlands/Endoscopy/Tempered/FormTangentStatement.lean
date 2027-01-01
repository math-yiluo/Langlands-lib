import Langlands.GroupScheme.FormIsometry
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange

/-! # Matrix images for a bilinear isometry group and its Lie algebra -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.Matrix

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The isometry inclusion with an optional determinant cut is faithful
after extension. Its tangent matrices are precisely the skew adjoints,
compatibly with extension of the coefficients. -/
def FormTangentStatement : Prop :=
  ∀ {F K Idx : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [Fintype Idx] [DecidableEq Idx] (J : Matrix Idx Idx F) (sl : Prop) [Decidable sl],
    IsUnit J →
    let images := fun (G : GroupScheme (Spec (CommRingCat.of F))) (ρ : MatrixRepresentation G Idx) =>
      let σ := ρ.baseChange (algebraBaseMap F K)
      let H := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
      let D := J.map (algebraMap F K)
      Mono ρ.hom.hom ∧ Mono σ.hom.hom ∧
      (∀ Q : Matrix Idx Idx K, Q ∈ Set.range (fun g : Lie.AffinePoints H K =>
          (σ.affineMatrix (CommAlgCat.of (CommRingCat.of K) K) g : Matrix Idx Idx K)) ↔
        IsUnit Q ∧ Qᵀ * D * Q = D ∧ (sl → Q.det = 1)) ∧
      (∀ Y : Matrix Idx Idx K, Y ∈ Set.range (σ.tangentMatrix K) ↔ Yᵀ * D + D * Y = 0) ∧
      (∀ Y : Matrix Idx Idx F, Y ∈ Set.range (ρ.tangentMatrix F) ↔ Yᵀ * J + J * Y = 0) ∧
      ∀ x : lieKernel G F, σ.tangentMatrix K (Lie.kernelFieldExtension (K := K) G x) =
        (ρ.tangentMatrix F x).map (algebraMap F K)
    images (FormIsometry.groupScheme (R := CommRingCat.of F) J sl)
      (FormIsometry.inclusion (R := CommRingCat.of F) J sl)

end Langlands.Endoscopy.Tempered
