import Langlands.GroupScheme.Torus.MultiplicativeTypeMonoClosedImmersionProof
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.Shimura.Unitary.SimilitudeScalarProduct

/-!
# The scalar torus of the similitude group

The scalar similitude with unit coordinate \(a\) has multiplier \(a^2\).
These maps on the coefficient algebras give the central scalar torus
inside the actual affine similitude group scheme.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open Langlands.GroupScheme

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ k A) (σ : AlgebraInvolution k A)

private def scalarPoints (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (Gm (Spec (CommRingCat.of k))).X) →* (T ⟶ (groupScheme b σ).X) :=
  (pointsEquiv b σ T).symm.toMonoidHom.comp
    ((σ.baseChange ((algΓ (CommRingCat.of k)).obj T).unop).scalarSimilitude.comp
      (Gm.pointsEquiv _ T).toMonoidHom)

private theorem scalarPoints_naturality {T T' : Over (Spec (CommRingCat.of k))}
    (a : T' ⟶ T) (x : T ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    scalarPoints b σ T' (a ≫ x) = a ≫ scalarPoints b σ T x := by
  apply (pointsEquiv b σ T').injective
  rw [pointsEquiv_naturality]
  simp only [scalarPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (changeCoefficients_scalar ((algΓ (CommRingCat.of k)).map a).unop.hom
      (Gm.pointsEquiv _ T x : Γ(T.left, ⊤))).symm
  · exact (_root_.map_pow (Units.map a.left.appTop.hom.toMonoidHom)
      (Gm.pointsEquiv _ T x) 2).symm

/-- Scalar units embedded in the similitude group with square multiplier. -/
def scalarTorus : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ groupScheme b σ :=
  homOfPoints (scalarPoints b σ) (scalarPoints_naturality b σ)

/-- The torus comparison has scalar unit and square multiplier on every test scheme. -/
theorem scalarTorus_points (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    pointsEquiv b σ T (x ≫ (scalarTorus b σ).hom.hom) =
      (σ.baseChange ((algΓ (CommRingCat.of k)).obj T).unop).scalarSimilitude
        (Gm.pointsEquiv _ T x) := by
  rw [scalarTorus, comp_homOfPoints]
  exact MulEquiv.apply_symm_apply _ _

private theorem scalarEmbedding_injective [Nontrivial A]
    (S : Type u) [CommRing S] [Algebra k S] :
    Function.Injective (algebraMap S (S ⊗[k] A)) :=
  Algebra.TensorProduct.includeLeft_injective (S := S) (algebraMap k A).injective

/-- The scalar torus is a closed subgroup for any nonzero algebra. -/
theorem scalarTorus_isClosedSubgroup [Nontrivial A] :
    IsClosedSubgroup (scalarTorus b σ) := by
  have : Mono (scalarTorus b σ).hom.hom := by
    constructor
    intro T x y h
    apply (Gm.pointsEquiv _ T).injective
    apply Units.ext
    apply scalarEmbedding_injective (k := k) (A := A) ((algΓ (CommRingCat.of k)).obj T).unop
    have he := congrArg (pointsEquiv b σ T) h
    rw [scalarTorus_points, scalarTorus_points] at he
    exact congrArg (fun z => z.val.1.val) he
  have : Mono (scalarTorus b σ).hom.hom.left := Over.mono_left_of_mono _
  exact MultiplicativeTypeMono.isClosedSubgroup_of_isDiagonalizable_affine
    (isSplitTorus_gm.isRelativeDiagonalizable) (scalarTorus b σ)

/-- The scalar torus commutes with the whole similitude group. -/
theorem scalarTorus_isCentral :
    IsCentral (scalarTorus b σ) := by
  intro T x
  rw [mem_center]
  intro T' a g
  rw [← Category.assoc]
  apply (pointsEquiv b σ T').injective
  rw [_root_.map_mul, _root_.map_mul, scalarTorus_points]
  exact ((σ.baseChange ((algΓ (CommRingCat.of k)).obj T').unop).scalarSimilitude_commute
    (Gm.pointsEquiv _ T' (a ≫ x)) (pointsEquiv b σ T' g)).eq

end Langlands.Shimura.AlgebraInvolution.SchemeModel
