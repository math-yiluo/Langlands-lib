import Langlands.GroupScheme.Torus.WeilRestrictionBaseChange
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Shimura.Unitary.RationalGroupScheme

/-! # Base change of the affine similitude group scheme -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open GroupScheme

universe u

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ R A) (σ : AlgebraInvolution R A)
  (S : CommRingCat.{u}) [Algebra R S]

local notation "s" => WeilGm.baseMap (CommRingCat.of R) S

/-- The pullback points of the similitude group scheme in scalar-extended coordinates. -/
def basePointsEquiv (T : Over (Spec S)) :
    (T ⟶ ((GroupScheme.baseChange s).obj (groupScheme b σ)).X) ≃*
      ((σ.baseChange S).baseChange ((algΓ S).obj T).unop).similitudes := by
  let _ := WeilGm.restrictedSectionsAlgebra (CommRingCat.of R) S T
  let _ := WeilGm.restrictedSectionsScalarTower (CommRingCat.of R) S T
  exact (GroupScheme.baseChangePointsEquiv s (groupScheme b σ) T).trans
    ((pointsEquiv b σ ((Over.map s).obj T)).trans
      (baseChangeTowerSimilitudes S (WeilGm.restrictedSections (CommRingCat.of R) S T) σ))

set_option backward.isDefEq.respectTransparency false in
theorem basePointsEquiv_naturality {T T' : Over (Spec S)}
    (a : T' ⟶ T) (x : T ⟶ ((GroupScheme.baseChange s).obj (groupScheme b σ)).X) :
    basePointsEquiv b σ S T' (a ≫ x) =
      (σ.baseChange S).baseChangeMap ((algΓ S).map a).unop
        (basePointsEquiv b σ S T x) := by
  simp only [basePointsEquiv, MulEquiv.trans_apply, GroupScheme.baseChangePointsEquiv_naturality]
  rw [pointsEquiv_naturality b σ ((Over.map s).map a)]
  let _ := WeilGm.restrictedSectionsAlgebra (CommRingCat.of R) S T
  let _ := WeilGm.restrictedSectionsAlgebra (CommRingCat.of R) S T'
  let _ := WeilGm.restrictedSectionsScalarTower (CommRingCat.of R) S T
  let _ := WeilGm.restrictedSectionsScalarTower (CommRingCat.of R) S T'
  exact baseChangeTowerSimilitudes_naturality
    (T := WeilGm.restrictedSections (CommRingCat.of R) S T)
    (U := WeilGm.restrictedSections (CommRingCat.of R) S T')
    σ ((algΓ S).map a).unop.hom _

/-- The similitude group scheme commutes with scalar extension of the algebra and
its involution. -/
def baseChangeIso :
    (GroupScheme.baseChange s).obj (groupScheme b σ) ≅ groupScheme (b.baseChange S) (σ.baseChange S) :=
  isoOfPointModels
    (fun T => ((σ.baseChange S).baseChange ((algΓ S).obj T).unop).similitudes)
    (fun a => (σ.baseChange S).baseChangeMap ((algΓ S).map a).unop)
    (basePointsEquiv b σ S) (pointsEquiv (b.baseChange S) (σ.baseChange S))
    (fun a x => basePointsEquiv_naturality b σ S a x)
    (fun a x => pointsEquiv_naturality (b.baseChange S) (σ.baseChange S) a x)

theorem baseChangeIso_hom_points (T : Over (Spec S))
    (x : T ⟶ ((GroupScheme.baseChange s).obj (groupScheme b σ)).X) :
    pointsEquiv (b.baseChange S) (σ.baseChange S) T (x ≫ (baseChangeIso b σ S).hom.hom.hom) =
      basePointsEquiv b σ S T x :=
  isoOfPointModels_hom
    (fun T => ((σ.baseChange S).baseChange ((algΓ S).obj T).unop).similitudes)
    (fun a => (σ.baseChange S).baseChangeMap ((algΓ S).map a).unop)
    (basePointsEquiv b σ S) (pointsEquiv (b.baseChange S) (σ.baseChange S))
    (fun a x => basePointsEquiv_naturality b σ S a x)
    (fun a x => pointsEquiv_naturality (b.baseChange S) (σ.baseChange S) a x) T x

end Langlands.Shimura.AlgebraInvolution.SchemeModel
