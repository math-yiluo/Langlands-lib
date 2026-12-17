import Langlands.Ngo.Grassmannian.GeometricBaseChange
import Langlands.GroupScheme.Loop.GrassmannianProduct
import Langlands.GroupScheme.Loop.GrassmannianRestrict
import Langlands.FieldTheory.EmbeddingTensorDecomposition

/-! # Proof: the affine Grassmannian after extension to an algebraically closed field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

open scoped TensorProduct

namespace Langlands.Ngo.GeometricBaseChange

open GroupScheme.Loop GroupScheme.Loop.GrassmannianRestrict FieldTheory.EmbeddingTensor

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- Restriction of scalars from `L`-algebras to `k`-algebras. -/
abbrev resk : _root_.CommAlgCat.{u} (CommRingCat.of L) ⥤ _root_.CommAlgCat.{u} (CommRingCat.of k) :=
  GroupScheme.SmoothNormalizer.res (_root_.CommAlgCat.of (CommRingCat.of k) L)

/-- The map `K ⊗[k] A → A`, `x ⊗ a ↦ σ(x) a`, as a map of `K`-algebras when `A` is a
`K`-algebra through `σ`. -/
def etaApp (σ : K →ₐ[k] L) (A : _root_.CommAlgCat.{u} (CommRingCat.of L)) :
    (CommAlgCat.extendScalars (CommRingCat.of k) K).obj ((resk (k := k)).obj A) ⟶
      (resσ (σ : K →+* L)).obj A :=
  letI : Algebra k A :=
    GroupScheme.SmoothNormalizer.resAlgebra (_root_.CommAlgCat.of (CommRingCat.of k) L) A
  haveI : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K A := ((algebraMap L A).comp (σ : K →+* L)).toAlgebra
  _root_.CommAlgCat.ofHom (X := K ⊗[k] A) (Y := A)
    { toRingHom := (evalTensor (A := A) σ).toRingHom
      commutes' := fun x => by
        change evalTensor (A := A) σ (x ⊗ₜ[k] 1) = algebraMap L A (σ x)
        rw [evalTensor_tmul, mul_one] }

theorem etaApp_tmul (σ : K →ₐ[k] L) (A : _root_.CommAlgCat.{u} (CommRingCat.of L)) (x : K)
    (a : (resk (k := k)).obj A) :
    (etaApp σ A).hom (x ⊗ₜ[k] a) = algebraMap L A (σ x) * (show A from a) := rfl

/-- The maps `etaApp σ`, natural in the `L`-algebra. -/
def eta (σ : K →ₐ[k] L) :
    resk (k := k) ⋙ CommAlgCat.extendScalars (CommRingCat.of k) K ⟶ resσ (σ : K →+* L) where
  app A := etaApp σ A
  naturality A A' g := by
    apply _root_.CommAlgCat.hom_ext
    apply AlgHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => exact (map_add _ s t).trans ((congrArg₂ (· + ·) hs ht).trans (map_add _ s t).symm)
    | tmul x a =>
      change (etaApp σ A').hom (x ⊗ₜ[k] g.hom a) = g.hom ((etaApp σ A).hom (x ⊗ₜ[k] a))
      refine (etaApp_tmul σ A' x (g.hom a)).trans ?_
      refine Eq.trans ?_ (congrArg g.hom (etaApp_tmul σ A x a)).symm
      exact ((map_mul g.hom _ _).trans (congrArg (· * g.hom a) (g.hom.commutes (σ x)))).symm

variable [Finite k] [Module.Finite k K] [IsAlgClosed L]

/-- The maps `x ⊗ a ↦ σ(x) a` decompose `K ⊗[k] A` as the product over the `k`-embeddings. -/
theorem etaApp_pi_bijective (A : _root_.CommAlgCat.{u} (CommRingCat.of L)) :
    Function.Bijective (RingHom.pi fun σ : K →ₐ[k] L => (etaApp σ A).hom.toRingHom) := by
  let : Algebra k A :=
    GroupScheme.SmoothNormalizer.resAlgebra (_root_.CommAlgCat.of (CommRingCat.of k) L) A
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact evalTensor_pi_bijective (k := k) (K := K) (L := L) A

end Langlands.Ngo.GeometricBaseChange

namespace Langlands.Ngo

open GroupScheme.Loop GroupScheme.Loop.GrassmannianRestrict GeometricBaseChange

/-- Proof of `GrassmannianGeometricBaseChangeStatement`. -/
theorem grassmannianGeometricBaseChange : GrassmannianGeometricBaseChangeStatement := by
  intro k K L _ _ _ _ _ _ _ _ G
  refine ⟨fun σ => Functor.whiskerRight (eta σ) (grassmannian (k := CommRingCat.of K) G) ≫
    comparison (σ : K →+* L) G, ?_⟩
  intro A
  have h₁ := GroupScheme.Loop.bijective_mapGrassmannian_of_bijective (G := G)
    (π := fun σ : K →ₐ[k] L => etaApp σ A) (etaApp_pi_bijective A)
  have h₂ := Function.Bijective.piMap
    (fun σ : K →ₐ[k] L => comparison_bijective (σ := (σ : K →+* L)) (G := G) A)
  exact h₂.comp h₁

end Langlands.Ngo
