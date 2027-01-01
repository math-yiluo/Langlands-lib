import Langlands.Stabilization.Singular.ZOrbitProjection
import Langlands.Stabilization.Elliptic.AdelicRegrouping

/-! # Geometric adelic fibres across a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Global GroupScheme Geometric.Descent Elliptic
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
universe u

/-- If the full centralizer of the image is connected reductive, projection
identifies the two geometric adelic loci, their ordinary conjugacy classes
and the stabilizers up to inverse image. -/
def ZAdelicFibreStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    letI : IsAffineHom H.X.hom := h.source_reductive.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : IsAffineHom G.X.hom := h.target_reductive.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let π := (AdelicGroupPoints.map F H G p).toMonoidHom
    ∀ x : rationalPoints H, SemisimplePoint.IsSemisimple x →
      let y := rationalPoints.map p x
      IsConnectedReductive (fullCentralizer h.target_reductive y).group →
      let X := ConjClasses.mk (extendSection F H (AlgebraicClosure F) x)
      let Y := ConjClasses.mk (extendSection F G (AlgebraicClosure F) y)
      Set.BijOn π (adelicLocus F H X) (adelicLocus F G Y) ∧
      (∀ a ∈ adelicLocus F H X, Subgroup.centralizer ({a} : Set (AdelicGroupPoints F H)) =
        (Subgroup.centralizer ({π a} : Set (AdelicGroupPoints F G))).comap π) ∧
      ∃ e : AdelicClasses F H X ≃ AdelicClasses F G Y,
        ∀ c, (e c).val = ConjClasses.map π c.val

end Langlands.Stabilization.Singular
