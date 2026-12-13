import Langlands.Shimura.Unitary.SimilitudeScalarTorus

/-! # Similitude scheme morphisms from involutive algebra maps -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {F A B : Type} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
  {I J : Type} [Fintype I] [Fintype J] (a : Module.Basis I F A) (b : Module.Basis J F B)
  (s : AlgebraInvolution F A) (t : AlgebraInvolution F B)
  (f : A →ₐ[F] B) (hf : ∀ x, f (s x) = t (f x))

variable (R : Type) [CommRing R] [Algebra F R]

/-- Extension of an involution-preserving algebra map on similitude points. -/
def mapAlgebraPoints : s.Points R →* t.Points R := by
  let j := Algebra.TensorProduct.map (AlgHom.id R R) f
  refine (s.baseChange R).map (t.baseChange R) j.toRingHom (RingHom.id R) ?_ j.commutes
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r x => exact congrArg (fun y => r ⊗ₜ[F] y) (hf x)
  | add x y hx hy => simp only [map_add, hx, hy]

variable {R}

private theorem mapAlgebraPoints_natural {T : Type} [CommRing T] [Algebra F T]
    (g : R →ₐ[F] T) (x : s.Points R) :
    mapAlgebraPoints s t f hf T (s.pointsMap g x) = t.pointsMap g (mapAlgebraPoints s t f hf R x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let j (U : Type) [CommRing U] [Algebra F U] :=
      Algebra.TensorProduct.map (AlgHom.id U U) f
    change j T (changeCoefficients g (x.val.1 : R ⊗[F] A)) =
      changeCoefficients g (j R (x.val.1 : R ⊗[F] A))
    generalize (x.val.1 : R ⊗[F] A) = z
    induction z using TensorProduct.inductionOn with
    | tmul r y => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  · rfl

private def mapAlgebraFunctor : s.similitudeFunctor ⟶ t.similitudeFunctor where
  app R := GrpCat.ofHom (mapAlgebraPoints s t f hf R)
  naturality R T g := by
    ext x
    exact mapAlgebraPoints_natural s t f hf g.hom x

/-- An algebra map preserving the involution induces a morphism of similitude schemes. -/
def mapAlgebra : groupScheme a s ⟶ groupScheme b t :=
  Corepresented.groupSchemeMap (R := CommRingCat.of F)
    (s.similitudeCorepresentableBy a) (t.similitudeCorepresentableBy b)
    (mapAlgebraFunctor s t f hf)

/-- The scheme morphism acts on every affine test by the tensor extension of the algebra map. -/
theorem mapAlgebra_affinePoints (U : CommAlgCat F) (x : (groupScheme a s).affinePoints U) :
    affinePointsEquiv b t U ((groupScheme a s).affinePointsTarget (mapAlgebra a b s t f hf) U x) =
      mapAlgebraPoints s t f hf U (affinePointsEquiv a s U x) :=
  Corepresented.groupSchemeMap_affinePoints (R := CommRingCat.of F) (s.similitudeCorepresentableBy a)
    (t.similitudeCorepresentableBy b) (mapAlgebraFunctor s t f hf) x

/-- The same formula holds over the global sections of any test scheme. -/
theorem mapAlgebra_points (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ (groupScheme a s).X) :
    pointsEquiv b t U (x ≫ (mapAlgebra a b s t f hf).hom.hom) =
      mapAlgebraPoints s t f hf ((algΓ (CommRingCat.of F)).obj U).unop (pointsEquiv a s U x) :=
  Corepresented.groupSchemeMap_points (R := CommRingCat.of F) (s.similitudeCorepresentableBy a)
    (t.similitudeCorepresentableBy b) (mapAlgebraFunctor s t f hf) x

/-- The scalar torus is functorial under this morphism. -/
theorem scalarTorus_comp_mapAlgebra : scalarTorus a s ≫ mapAlgebra a b s t f hf = scalarTorus b t := by
  apply hom_ext_points
  intro U x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  apply (pointsEquiv b t U).injective
  rw [mapAlgebra_points, scalarTorus_points, scalarTorus_points]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (Algebra.TensorProduct.map (AlgHom.id _ _) f).commutes _
  · rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
