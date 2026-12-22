import Langlands.Stabilization.Elliptic.FirstObstruction

/-! # Cocenter approximation for the centralizer torus over the geometric adeles -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A geometric adelic point of the centralizer torus whose image in the cocenter is Galois
invariant becomes, after a correction by a geometric point of the torus with Galois invariant
cocenter image, a product of a derived element and an adelic point in each double coset of the
derived group. -/
def CocenterApproximationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G), r.IsRegularElliptic →
    let incl := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)).op
    let torusImage : OverAdeles F r.a.torus.toGrp →* OverAdeles F G :=
      (r.ψ.toFun incl).toMonoidHom.comp (GroupScheme.affinePointsTarget r.a.torus.toGrp
        r.a.inclusion (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F)))
    let ιB := GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus)
      (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))
    let ιK := GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F (AlgebraicClosure F))
    ∀ t : OverAdeles F r.a.torus.toGrp,
      (∀ σ : Gal(AlgebraicClosure F/F), ∃ e, ιB e = t *
        (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) r.a.torus.toGrp σ t)⁻¹) →
    ∀ g : OverAdeles F r.D,
      ∃ (w : Lie.AffinePoints r.a.torus.toGrp (AlgebraicClosure F))
        (ε : Gal(AlgebraicClosure F/F) → Lie.AffinePoints r.a.scTorus.toGrp (AlgebraicClosure F))
        (u : OverAdeles F r.D) (k : AdelicGroupPoints F G),
        (∀ σ, ιK (ε σ) = w * (Lie.affineMap r.a.torus.toGrp σ.toAlgHom w)⁻¹) ∧
        torusImage (geometricDiagonal F r.a.torus.toGrp w * t) * r.derivedImage g =
          r.derivedImage u * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G k

end Langlands.Stabilization.Elliptic
