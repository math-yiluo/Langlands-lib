import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.RestrictedAffinePointEndomorphism
import Langlands.GroupScheme.AffineWeilTorusAdjunction

/-! # Integral models from comparison on affine tests -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffinePointComparison

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (G : GroupScheme (Spec (CommRingCat.of R)))

/-- The base change to `S` represents the restriction of points to `S`-algebras. -/
def scalarIso : ((baseChange (Spec.algebraMap R S)).obj G).affinePointFunctor ≅
    AffineWeil.restrictScalars R S ⋙ G.affinePointFunctor :=
  RestrictedAffinePoints.pointIso (CommAlgCat.of (CommRingCat.of R) S) G

theorem scalarIso_left (A : CommAlgCat.{u} (CommRingCat.of S))
    (x : ((baseChange (Spec.algebraMap R S)).obj G).affinePoints A) :
    ((scalarIso S G).hom.app A x).left =
      x.left ≫ pullback.fst G.X.hom (Spec.algebraMap R S) := by
  change 𝟙 _ ≫ (x.left ≫ pullback.fst G.X.hom (Spec.algebraMap R S)) = _
  exact Category.id_comp _

variable {G} {H : GroupScheme (Spec (CommRingCat.of R))}

private theorem pullback_left {Y Z : Scheme.{u}} (b : Z ⟶ Y) {U V : Over Y}
    (f : U ⟶ V) {T : Over Z} (x : T ⟶ (Over.pullback b).obj U) :
    (x ≫ (Over.pullback b).map f).left ≫ pullback.fst V.hom b =
      (x.left ≫ pullback.fst U.hom b) ≫ f.left := by
  simp [Category.assoc]

theorem scalarIso_comp (f : G ⟶ H) (A : CommAlgCat.{u} (CommRingCat.of S))
    (x : ((baseChange (Spec.algebraMap R S)).obj G).affinePoints A) :
    (scalarIso S H).hom.app A (x ≫ ((baseChange (Spec.algebraMap R S)).map f).hom.hom) =
      (scalarIso S G).hom.app A x ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  refine (scalarIso_left S H A _).trans ?_
  change (x ≫ (Over.pullback (Spec.algebraMap R S)).map f.hom.hom).left ≫
    pullback.fst H.X.hom (Spec.algebraMap R S) =
    ((scalarIso S G).hom.app A x).left ≫ f.hom.hom.left
  rw [scalarIso_left]
  exact pullback_left (Spec.algebraMap R S) f.hom.hom x

variable [IsAffine G.X.left] [IsAffine H.X.left]
  (α : G.affinePointFunctor ⟶ H.affinePointFunctor)

/-- A transformation of affine point functors that becomes invertible on
`S`-algebras induces a morphism that becomes an isomorphism over `S`. -/
theorem isIso_baseChange_map
    (h : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R S) α)) :
    IsIso ((baseChange (Spec.algebraMap R S)).map (map α)) := by
  have : IsAffine ((baseChange (Spec.algebraMap R S)).obj G).X.left := by
    change IsAffine (pullback G.X.hom (Spec.algebraMap R S))
    infer_instance
  have : IsAffine ((baseChange (Spec.algebraMap R S)).obj H).X.left := by
    change IsAffine (pullback H.X.hom (Spec.algebraMap R S))
    infer_instance
  let e := scalarIso S G ≪≫ asIso (Functor.whiskerLeft (AffineWeil.restrictScalars R S) α)
    ≪≫ (scalarIso S H).symm
  have eq : (baseChange (Spec.algebraMap R S)).map (map α) = (iso e).hom := by
    apply hom_ext
    intro A x
    rw [iso_hom_points]
    apply (ConcreteCategory.bijective_of_isIso ((scalarIso S H).hom.app A)).1
    rw [scalarIso_comp]
    refine (map_points α ((AffineWeil.restrictScalars R S).obj A)
      ((scalarIso S G).hom.app A x)).trans ?_
    let y := α.app ((AffineWeil.restrictScalars R S).obj A) ((scalarIso S G).hom.app A x)
    change y = (scalarIso S H).hom.app A ((scalarIso S H).inv.app A y)
    exact (ConcreteCategory.congr_hom ((scalarIso S H).app A).inv_hom_id y).symm
  rw [eq]
  infer_instance

end Langlands.GroupScheme.AffinePointComparison

namespace Langlands.GroupScheme.IntegralModel

variable {R : Type u} [CommRing R] [IsDomain R] (F : Type u)
  [Field F] [Algebra R F] [IsFractionRing R F]
  {G H : GroupScheme (Spec (CommRingCat.of R))} [IsAffine G.X.left] [IsAffine H.X.left]
  (α : G.affinePointFunctor ⟶ H.affinePointFunctor)
  (h : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) α))
  [Smooth H.X.hom]

/-- Regard the target of the comparison as a model of the generic fibre of the
source. Its identification goes in the inverse direction to the comparison. -/
def ofAffineComparison
    (h : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) α)) :
    IntegralModel R F ((baseChange (Spec.algebraMap R F)).obj G) :=
  haveI := AffinePointComparison.isIso_baseChange_map F α h
  { group := H
    affine := isAffineHom_of_isAffine _
    genericIso := (asIso ((baseChange (Spec.algebraMap R F)).map
      (AffinePointComparison.map α))).symm }

theorem ofAffineComparison_compatible :
    (baseChange (Spec.algebraMap R F)).map (AffinePointComparison.map α) ≫
      (ofAffineComparison F α h).genericIso.hom = 𝟙 _ := by
  have := AffinePointComparison.isIso_baseChange_map F α h
  exact (asIso ((baseChange (Spec.algebraMap R F)).map
    (AffinePointComparison.map α))).hom_inv_id

end Langlands.GroupScheme.IntegralModel
