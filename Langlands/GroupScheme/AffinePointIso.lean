import Langlands.GroupScheme.Rational.SplitTorusVectorExtension
import Langlands.GroupScheme.Multiplicative

/-!
# Isomorphisms of affine group schemes from their points on affine tests

Over a field `k`, an affine group scheme is determined by its points on affine test
algebras: a family of group isomorphisms `G(A) ≃* H(A)`, natural in the commutative
`k`-algebra `A`, comes from a unique isomorphism `G ≅ H` of group schemes
(`isoOfAffinePoints`). See the paired Markdown.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace AffinePointIso

open PointedCoordinateWeights

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left]

/-- The morphism of underlying schemes induced by a natural family of maps on affine
points. -/
def schemeHom (φ : ∀ A : CommAlgCat.{u} (CommRingCat.of k), G.affinePoints A → H.affinePoints A) :
    G.X ⟶ H.X :=
  homOfAffinePoints (V := G.X) (W := H.X) fun A _ _ v => φ (CommAlgCat.of (CommRingCat.of k) A) v

/-- The induced morphism restricts to the given maps on affine points. -/
theorem comp_schemeHom
    (φ : ∀ A : CommAlgCat.{u} (CommRingCat.of k), G.affinePoints A → H.affinePoints A)
    (hφ : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (v : G.affinePoints A),
      φ B (G.affinePointMap f v) = H.affinePointMap f (φ A v))
    (A : CommAlgCat.{u} (CommRingCat.of k)) (v : G.affinePoints A) :
    v ≫ schemeHom φ = φ A v :=
  comp_homOfAffinePoints (V := G.X) (W := H.X)
    (fun A _ _ v => φ (CommAlgCat.of (CommRingCat.of k) A) v)
    (fun _ _ _ _ _ _ f v => (hφ (CommAlgCat.ofHom f) v).symm) (A := A) v

/-- A natural family of homomorphisms on affine points induces a multiplicative morphism
of schemes: it is multiplicative on the universal pair of points. -/
theorem mul_comp_schemeHom
    (φ : ∀ A : CommAlgCat.{u} (CommRingCat.of k), G.affinePoints A →* H.affinePoints A)
    (hφ : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (v : G.affinePoints A),
      φ B (G.affinePointMap f v) = H.affinePointMap f (φ A v))
    {T : Over (Spec (CommRingCat.of k))} (x y : T ⟶ G.X) :
    (x * y) ≫ schemeHom (fun A => φ A) = (x ≫ schemeHom (fun A => φ A)) *
      (y ≫ schemeHom (fun A => φ A)) := by
  have huniv : (fst G.X G.X * snd G.X G.X) ≫ schemeHom (fun A => φ A) =
      (fst G.X G.X ≫ schemeHom (fun A => φ A)) * (snd G.X G.X ≫ schemeHom (fun A => φ A)) := by
    apply PointedCoordinateWeights.affine_hom_ext
    intro A _ _ v
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    rw [comp_schemeHom (fun A => φ A) hφ, comp_schemeHom (fun A => φ A) hφ,
      comp_schemeHom (fun A => φ A) hφ, map_mul]
  have hxy : x * y = lift x y ≫ (fst G.X G.X * snd G.X G.X) := by
    rw [MonObj.comp_mul, lift_fst, lift_snd]
  rw [hxy, Category.assoc, huniv, MonObj.comp_mul]
  simp only [← Category.assoc, lift_fst, lift_snd]

end AffinePointIso

open AffinePointIso

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [IsAffine H.X.left]

/-- **Affine Yoneda for group schemes.** A family of group isomorphisms between the points
of two affine group schemes over a field on all affine test algebras, natural in the test
algebra, is induced by an isomorphism of group schemes. -/
def isoOfAffinePoints
    (e : ∀ A : CommAlgCat.{u} (CommRingCat.of k), G.affinePoints A ≃* H.affinePoints A)
    (he : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (v : G.affinePoints A),
      e B (G.affinePointMap f v) = H.affinePointMap f (e A v)) : G ≅ H := by
  have he' : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (v : H.affinePoints A),
      (e B).symm (H.affinePointMap f v) = G.affinePointMap f ((e A).symm v) := by
    intro A B f v
    apply (e B).injective
    rw [MulEquiv.apply_symm_apply, he, MulEquiv.apply_symm_apply]
  let Φ := schemeHom (G := G) (H := H) (fun A => (e A).toMonoidHom)
  let Ψ := schemeHom (G := H) (H := G) (fun A => (e A).symm.toMonoidHom)
  have hΦ : ∀ A v, v ≫ Φ = e A v := comp_schemeHom (fun A => (e A).toMonoidHom) he
  have hΨ : ∀ A v, v ≫ Ψ = (e A).symm v := comp_schemeHom (fun A => (e A).symm.toMonoidHom) he'
  have hΦΨ : Φ ≫ Ψ = 𝟙 G.X := by
    apply PointedCoordinateWeights.affine_hom_ext
    intro A _ _ v
    rw [← Category.assoc, hΦ, hΨ, MulEquiv.symm_apply_apply, Category.comp_id]
  have hΨΦ : Ψ ≫ Φ = 𝟙 H.X := by
    apply PointedCoordinateWeights.affine_hom_ext
    intro A _ _ v
    rw [← Category.assoc, hΨ, hΦ, MulEquiv.apply_symm_apply, Category.comp_id]
  exact isoOfPoints
    (fun T =>
      { toFun := fun x => x ≫ Φ
        invFun := fun y => y ≫ Ψ
        left_inv := fun x => by simp only [Category.assoc, hΦΨ, Category.comp_id]
        right_inv := fun y => by simp only [Category.assoc, hΨΦ, Category.comp_id]
        map_mul' := fun x y => mul_comp_schemeHom (fun A => (e A).toMonoidHom) he x y })
    (fun a x => Category.assoc a x Φ)

end Langlands.GroupScheme
