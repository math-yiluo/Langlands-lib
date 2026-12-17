import Langlands.GroupScheme.Lie.AffineCoordinates
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Producing group-valued transformations from universal points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.Ngo.Cameral

variable {R : Type u} [CommRing R] (J : GroupScheme (Spec (CommRingCat.of R))) [IsAffineHom J.X.hom]

local notation "O" => Lie.coordinateAlgebra J
local notation "OO" => (O ⊗[R] O)
local notation "leftIncl" => (Algebra.TensorProduct.includeLeft : O →ₐ[R] OO)
local notation "rightIncl" => (Algebra.TensorProduct.includeRight : O →ₐ[R] OO)

/-- The point with identity coordinates. -/
def univ : Lie.AffinePoints J O := (Lie.pointCoordinates J).symm (AlgHom.id R O)

/-- The coordinates of the product of the two universal points. -/
def pointComul : O →ₐ[R] OO :=
  Lie.pointCoordinates J (Lie.affineMap J leftIncl (univ J) * Lie.affineMap J rightIncl (univ J))

theorem map_univ {A : Type u} [CommRing A] [Algebra R A] (a : Lie.AffinePoints J A) :
    Lie.affineMap J (Lie.pointCoordinates J a) (univ J) = a := by
  apply (Lie.pointCoordinates J).injective
  rw [Lie.pointCoordinates_naturality, univ, Equiv.apply_symm_apply, AlgHom.comp_id]

theorem map_pointComul : Lie.affineMap J (pointComul J) (univ J) =
    Lie.affineMap J leftIncl (univ J) * Lie.affineMap J rightIncl (univ J) := map_univ J _

private theorem coordinates_mul {A : Type u} [CommRing A] [Algebra R A]
    (a b : Lie.AffinePoints J A) (m : OO →ₐ[R] A)
    (ha : m.comp leftIncl = Lie.pointCoordinates J a)
    (hb : m.comp rightIncl = Lie.pointCoordinates J b) :
    m.comp (pointComul J) = Lie.pointCoordinates J (a * b) := by
  unfold pointComul
  rw [← Lie.pointCoordinates_naturality J m, map_mul, ← Lie.affineMap_comp J leftIncl m,
    ← Lie.affineMap_comp J rightIncl m,
    ha, hb, map_univ, map_univ]

variable (F : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u})

private theorem map_comp_apply {A C : CommAlgCat.{u} (CommRingCat.of R)}
    {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) (u : F.obj A) :
    F.map (CommAlgCat.ofHom (g.comp f)) u = F.map (CommAlgCat.ofHom g) (F.map (CommAlgCat.ofHom f) u) :=
  ConcreteCategory.congr_hom (F.map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)) u

/-- A point satisfying the multiplication condition on a pair of independent
universal points induces a natural transformation with homomorphic components. -/
theorem exists_of_univ (v : F.obj O)
    (hv : F.map (CommAlgCat.ofHom (pointComul J)) v =
      F.map (CommAlgCat.ofHom leftIncl) v * F.map (CommAlgCat.ofHom rightIncl) v) :
    ∃ j : affinePointFunctor J ⟶ F, ∀ (A : CommAlgCat.{u} (CommRingCat.of R))
      (a : affinePoints J A), j.app A a = F.map (CommAlgCat.ofHom (Lie.pointCoordinates J a)) v := by
  let e (A : CommAlgCat.{u} (CommRingCat.of R)) (a : affinePoints J A) :=
    F.map (CommAlgCat.ofHom (Lie.pointCoordinates J a)) v
  have he (A : CommAlgCat.{u} (CommRingCat.of R)) (a b : affinePoints J A) :
      e A (a * b) = e A a * e A b := by
    let m := Algebra.TensorProduct.lift (Lie.pointCoordinates J a) (Lie.pointCoordinates J b)
      (fun _ _ => Commute.all _ _)
    have ha : m.comp leftIncl = Lie.pointCoordinates J a := by
      ext r; simp [m]
    have hb : m.comp rightIncl = Lie.pointCoordinates J b := by
      ext r; simp [m]
    have hm := coordinates_mul J a b m ha hb
    unfold e
    rw [← hm, map_comp_apply F (A := O) (C := A) (pointComul J) m v, hv, map_mul,
      ← map_comp_apply F (A := O) (C := A) leftIncl m v,
      ← map_comp_apply F (A := O) (C := A) rightIncl m v, ha, hb]
  let j : affinePointFunctor J ⟶ F :=
    { app := fun A => GrpCat.ofHom (MonoidHom.mk' (e A) (he A))
      naturality := by
        intro A C f
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro a
        change e C (Lie.affineMap J f.hom a) = F.map f (e A a)
        unfold e
        rw [Lie.pointCoordinates_naturality, map_comp_apply]
        rfl }
  exact ⟨j, fun _ _ => rfl⟩

end Langlands.Ngo.Cameral
