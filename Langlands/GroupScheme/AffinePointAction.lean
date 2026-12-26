import Langlands.GroupScheme.VectorGroupQuotient
import Langlands.GroupScheme.Lie.AffineCoordinates

/-! # Actions of affine group schemes from natural actions on algebra-valued points -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffinePointAction

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}}

/-- The global sections of a test scheme, as an algebra over the base. -/
abbrev sections (T : Over (Spec R)) : CommAlgCat.{u} R := ((algΓ R).obj T).unop

/-- The canonical map of a test scheme to the spectrum of its global sections. -/
abbrev toSpec (T : Over (Spec R)) : T ⟶ (algSpec R).obj (op (CommAlgCat.of R (sections T))) :=
  (algΓAlgSpecAdjunction R).unit.app T

/-- The algebra map of global sections induced by a morphism of test schemes. -/
abbrev sectionsMap {T T' : Over (Spec R)} (a : T' ⟶ T) : sections T →ₐ[R] sections T' :=
  ((algΓ R).map a).unop.hom

theorem toSpec_naturality {T T' : Over (Spec R)} (a : T' ⟶ T) :
    a ≫ toSpec T = toSpec T' ≫ (algSpec R).map (CommAlgCat.ofHom (sectionsMap a)).op :=
  (algΓAlgSpecAdjunction R).unit.naturality a

section Points

variable (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

/-- A point of an affine group over a test scheme, as a point over its global sections. -/
def toAffine {T : Over (Spec R)} (x : T ⟶ G.X) : Lie.AffinePoints G (sections T) :=
  (algSpec R).map (((algΓAlgSpecAdjunction R).homEquiv T _).symm
    (x ≫ (Lie.coordinateIso G).inv)) ≫ (Lie.coordinateIso G).hom

variable {G}

@[simp]
theorem toSpec_comp_toAffine {T : Over (Spec R)} (x : T ⟶ G.X) :
    toSpec T ≫ toAffine G x = x := by
  have h := ((algΓAlgSpecAdjunction R).homEquiv T _).apply_symm_apply
    (x ≫ (Lie.coordinateIso G).inv)
  rw [Adjunction.homEquiv_unit] at h
  rw [toAffine, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Points over the global sections are determined by their restrictions to the test
scheme. -/
theorem toSpec_comp_injective {T : Over (Spec R)} {y z : Lie.AffinePoints G (sections T)}
    (h : toSpec T ≫ y = toSpec T ≫ z) : y = z := by
  have hy := algSpec.fullyFaithful.map_preimage (y ≫ (Lie.coordinateIso G).inv)
  have hz := algSpec.fullyFaithful.map_preimage (z ≫ (Lie.coordinateIso G).inv)
  have e : (algΓAlgSpecAdjunction R).homEquiv T _
        (algSpec.fullyFaithful.preimage (y ≫ (Lie.coordinateIso G).inv)) =
      (algΓAlgSpecAdjunction R).homEquiv T _
        (algSpec.fullyFaithful.preimage (z ≫ (Lie.coordinateIso G).inv)) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hy, hz, ← Category.assoc,
      ← Category.assoc, h]
  have e2 := ((algΓAlgSpecAdjunction R).homEquiv T _).injective e
  have e3 : y ≫ (Lie.coordinateIso G).inv = z ≫ (Lie.coordinateIso G).inv := by
    rw [← hy, ← hz, e2]
  simpa using congrArg (· ≫ (Lie.coordinateIso G).hom) e3

theorem toAffine_eq_iff {T : Over (Spec R)} (x : T ⟶ G.X) (y : Lie.AffinePoints G (sections T)) :
    toAffine G x = y ↔ toSpec T ≫ y = x := by
  constructor
  · rintro rfl
    exact toSpec_comp_toAffine x
  · intro h
    apply toSpec_comp_injective
    rw [toSpec_comp_toAffine, h]

theorem toAffine_comp {T T' : Over (Spec R)} (a : T' ⟶ T) (x : T ⟶ G.X) :
    toAffine G (a ≫ x) = Lie.affineMap G (sectionsMap a) (toAffine G x) := by
  rw [toAffine_eq_iff, Lie.affineMap_apply, ← Category.assoc, ← toSpec_naturality,
    Category.assoc, toSpec_comp_toAffine]

theorem toAffine_one (T : Over (Spec R)) : toAffine G (1 : T ⟶ G.X) = 1 := by
  rw [toAffine_eq_iff, MonObj.comp_one]

theorem toAffine_mul {T : Over (Spec R)} (x y : T ⟶ G.X) :
    toAffine G (x * y) = toAffine G x * toAffine G y := by
  rw [toAffine_eq_iff, MonObj.comp_mul, toSpec_comp_toAffine, toSpec_comp_toAffine]

/-- The unit of an algebra into the global sections of its spectrum. -/
abbrev counitMap (B : Type u) [CommRing B] [Algebra R B] :
    B →ₐ[R] sections ((algSpec R).obj (op (CommAlgCat.of R B))) :=
  ((algΓAlgSpecAdjunction R).counit.app (op (CommAlgCat.of R B))).unop.hom

theorem toSpec_comp_counitMap (B : Type u) [CommRing B] [Algebra R B] :
    toSpec ((algSpec R).obj (op (CommAlgCat.of R B))) ≫
      (algSpec R).map (CommAlgCat.ofHom (counitMap B)).op = 𝟙 _ :=
  (algΓAlgSpecAdjunction R).right_triangle_components (op (CommAlgCat.of R B))

theorem toAffine_affine {B : Type u} [CommRing B] [Algebra R B] (x : Lie.AffinePoints G B) :
    toAffine G x = Lie.affineMap G (counitMap B) x := by
  rw [toAffine_eq_iff, Lie.affineMap_apply, ← Category.assoc, toSpec_comp_counitMap,
    Category.id_comp]

end Points

variable (H G : GroupScheme (Spec R)) [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
  (Φ : ∀ (B : Type u) [CommRing B] [Algebra R B],
    Lie.AffinePoints H B → Lie.AffinePoints G B → Lie.AffinePoints G B)
  (hnat : ∀ {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (f : B →ₐ[R] B') (h : Lie.AffinePoints H B) (g : Lie.AffinePoints G B),
    Lie.affineMap G f (Φ B h g) = Φ B' (Lie.affineMap H f h) (Lie.affineMap G f g))
  (hone : ∀ (B : Type u) [CommRing B] [Algebra R B] (g : Lie.AffinePoints G B), Φ B 1 g = g)
  (hmul : ∀ (B : Type u) [CommRing B] [Algebra R B] (h h' : Lie.AffinePoints H B)
    (g : Lie.AffinePoints G B), Φ B (h * h') g = Φ B h (Φ B h' g))
  (hmulr : ∀ (B : Type u) [CommRing B] [Algebra R B] (h : Lie.AffinePoints H B)
    (g g' : Lie.AffinePoints G B), Φ B h (g * g') = Φ B h g * Φ B h g')

/-- The action on points over an arbitrary test scheme, through its global sections. -/
def pointAction (T : Over (Spec R)) (h : T ⟶ H.X) (g : T ⟶ G.X) : T ⟶ G.X :=
  toSpec T ≫ Φ (sections T) (toAffine H h) (toAffine G g)

theorem toAffine_pointAction (T : Over (Spec R)) (h : T ⟶ H.X) (g : T ⟶ G.X) :
    toAffine G (pointAction H G Φ T h g) = Φ (sections T) (toAffine H h) (toAffine G g) := by
  rw [toAffine_eq_iff]
  rfl

include hnat in
theorem pointAction_naturality {T T' : Over (Spec R)} (a : T' ⟶ T) (h : T ⟶ H.X)
    (g : T ⟶ G.X) : a ≫ pointAction H G Φ T h g = pointAction H G Φ T' (a ≫ h) (a ≫ g) := by
  rw [pointAction, pointAction, ← Category.assoc, toSpec_naturality, Category.assoc,
    ← Lie.affineMap_apply, hnat, toAffine_comp, toAffine_comp]

/-- The action by automorphisms determined by a natural action on algebra-valued points. -/
def ofAffinePoints : AutomorphicAction H G :=
  AutomorphicAction.ofPoints (pointAction H G Φ)
    (fun a h g => pointAction_naturality H G Φ hnat a h g)
    (fun T g => by
      rw [pointAction, toAffine_one, hone, toSpec_comp_toAffine])
    (fun T h h' g => by
      rw [pointAction, pointAction, toAffine_mul, hmul, toAffine_pointAction H G Φ])
    (fun T h g g' => by
      rw [pointAction, pointAction, pointAction, toAffine_mul, hmulr, MonObj.comp_mul])

theorem ofAffinePoints_act {B : Type u} [CommRing B] [Algebra R B] (h : Lie.AffinePoints H B)
    (g : Lie.AffinePoints G B) :
    (ofAffinePoints H G Φ hnat hone hmul hmulr).act h g = Φ B h g := by
  rw [ofAffinePoints, AutomorphicAction.ofPoints_act _
    (fun a h g => pointAction_naturality H G Φ hnat a h g), pointAction, toAffine_affine,
    toAffine_affine, ← hnat, Lie.affineMap_apply, ← Category.assoc, toSpec_comp_counitMap,
    Category.id_comp]

end Langlands.GroupScheme.AffinePointAction
