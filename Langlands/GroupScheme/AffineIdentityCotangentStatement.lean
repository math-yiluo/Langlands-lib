import Langlands.AbelianScheme.LieFunctor
import Langlands.GroupScheme.AffineHopfMorphism
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The affine comparison for the cotangent space at the identity -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.AffineIdentityComparison

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

/-- The kernel of the Hopf counit. -/
def augmentation (G : CommGroupScheme S) [IsAffine G.toGrp.X.left] :
    Ideal (Langlands.GroupScheme.AffineCoordinates.hopfAlgebra G.toGrp) :=
  RingHom.ker (Bialgebra.counitAlgHom k _).toRingHom

/-- Pullback on the augmentation ideal modulo its square. -/
def pullCotangent (G H : CommGroupScheme S) [IsAffine G.toGrp.X.left]
    [IsAffine H.toGrp.X.left] (f : G ⟶ H) :
    (augmentation H).Cotangent →ₗ[k] (augmentation G).Cotangent :=
  let a := (Langlands.GroupScheme.AffineHopfMorphism.pullback (CommGroupScheme.groupHom f)).hom
  Ideal.mapCotangent _ _ a.toAlgHom (by
    intro x hx
    exact (CoalgHomClass.counit_comp_apply a x).trans hx)

/-- Global sections with scalars restricted along the canonical map from the field. -/
def sectionsFunctor (k : Type u) [Field k] : (Spec (CommRingCat.of k)).Modules ⥤ ModuleCat.{u} k :=
  SheafOfModules.evaluation (Spec (CommRingCat.of k)).ringCatSheaf (Opposite.op ⊤) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- Sections of relative differentials pulled back along the identity. -/
abbrev omega (G : CommGroupScheme S) :=
  (sectionsFunctor k).obj (Langlands.GroupScheme.cotangentAtIdentity G.toGrp)

/-- Natural comparison for all affine commutative groups over a field. -/
def AffineIdentityCotangentStatement : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine G.toGrp.X.left],
      (augmentation G).Cotangent ≃ₗ[k] omega G,
    ∀ (G H : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine G.toGrp.X.left]
      [IsAffine H.toGrp.X.left] (f : G ⟶ H) (x : (augmentation H).Cotangent),
      e G (pullCotangent G H f x) =
        (sectionsFunctor k).map (Langlands.GroupScheme.cotangentMap (CommGroupScheme.groupHom f)) (e H x)

end Langlands.GroupScheme.AffineIdentityComparison
