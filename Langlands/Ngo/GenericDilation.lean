import Langlands.GroupScheme.AffineGmAction
import Langlands.GroupScheme.SchemeAction
import Langlands.AlgebraicGeometry.AffinePointGluing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! # Testing dilation equivariance at a generic point -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.GmCoordinateAction
open Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.GenericDilation

variable {R : CommRingCat.{u}} {B C D : CommAlgCat.{u} R}

abbrev affine (B : CommAlgCat.{u} R) := (algSpec R).obj (op B)

private def point (x : B ⟶ C) : affine C ⟶ affine B := (algSpec R).map x.op

private theorem point_comp (x : B ⟶ C) (f : C ⟶ D) :
    point f ≫ point x = point (x ≫ f) := ((algSpec R).map_comp f.op x.op).symm

private theorem point_surjective (x : affine C ⟶ affine B) : ∃ f : B ⟶ C, point f = x :=
  ⟨(algSpec.fullyFaithful.preimage x).unop, algSpec.fullyFaithful.map_preimage x⟩

private theorem cancel (i : C ⟶ D) (hi : Function.Injective i.hom)
    {x y : affine C ⟶ affine B} (h : point i ≫ x = point i ≫ y) : x = y := by
  obtain ⟨x, rfl⟩ := point_surjective x
  obtain ⟨y, rfl⟩ := point_surjective y
  rw [point_comp, point_comp] at h
  have e : x ≫ i = y ≫ i := Quiver.Hom.op_inj ((algSpec R).map_injective h)
  apply congrArg point
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro c
  exact hi (congrArg (fun f : B ⟶ D => f.hom c) e)

private theorem constant_injective (B : CommAlgCat.{u} R) :
    Function.Injective (constant B).hom := by
  have h : Function.LeftInverse (evaluate (𝟙 B) 1).hom (constant B).hom := by
    intro b
    exact congrArg (fun f : B ⟶ B => f.hom b) (constant_evaluate (𝟙 B) 1)
  exact h.injective

private theorem genericPoint (B : CommAlgCat.{u} R) [IsDomain B] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra R K) (_ : IsAlgClosed K)
      (f : B ⟶ CommAlgCat.of R K), Function.Injective f.hom := by
  let K := AlgebraicClosure (FractionRing B)
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R B K), ?_⟩
  change Function.Injective (algebraMap B K)
  rw [IsScalarTower.algebraMap_eq B (FractionRing B) K]
  exact (algebraMap (FractionRing B) K).injective.comp (IsFractionRing.injective B _)

/-- For affine schemes over a ring, with integral source, equivariance for
multiplicative group actions can be checked on geometric generic points. -/
theorem equivariant [IsDomain B] (a : SchemeAction (Gm (Spec R)).toGrp (affine B))
    (d : SchemeAction (Gm (Spec R)).toGrp (affine D)) (χ : affine B ⟶ affine D)
    (h : ∀ (K : Type u) [Field K] [Algebra R K] [IsAlgClosed K]
      (t : Kˣ) (x : B ⟶ CommAlgCat.of R K), Function.Injective x.hom →
      a.act (unitPoint (C := CommAlgCat.of R K) t) ((algSpec R).map x.op) ≫ χ =
        d.act (unitPoint (C := CommAlgCat.of R K) t) ((algSpec R).map x.op ≫ χ))
    {T : Over (Spec R)} (t : T ⟶ (Gm (Spec R)).X) (x : T ⟶ affine B) :
    a.act t x ≫ χ = d.act t (x ≫ χ) := by
  have hu : a.act (unitPoint (universal B)) (point (constant B)) ≫ χ =
      d.act (unitPoint (universal B)) (point (constant B) ≫ χ) := by
    have : IsDomain (laurentAlgebra B) := inferInstanceAs (IsDomain (LaurentPolynomial B))
    obtain ⟨K, _, _, _, f, hf⟩ := genericPoint (laurentAlgebra B)
    apply cancel f hf
    rw [← Category.assoc, a.naturality, d.naturality, ← Category.assoc,
      point_comp, show point f ≫ unitPoint (universal B) = _ from (unitPoint_map f _).symm]
    exact h K _ (constant B ≫ f) (hf.comp (constant_injective B))
  apply over_hom_ext (R := R)
  intro A _ _ z
  let C := CommAlgCat.of R A
  obtain ⟨y, hy⟩ := point_surjective (C := C) (z ≫ x)
  let u : Cˣ := Gm.affinePointsEquiv ((algSpec R).obj (op C)).hom (z ≫ t)
  have ht : unitPoint (C := C) u = z ≫ t := (Gm.affinePointsEquiv _).symm_apply_apply _
  have he := congrArg (fun g => point (evaluate y u) ≫ g) hu
  rw [← Category.assoc, a.naturality, d.naturality, ← Category.assoc,
    point_comp, constant_evaluate y u, show point (evaluate y u) ≫ unitPoint (universal B) = _
      from (unitPoint_map (evaluate y u) _).symm, map_evaluate_universal, ht, hy] at he
  rw [← Category.assoc, a.naturality, d.naturality, ← Category.assoc z x]
  exact he

end Langlands.Ngo.GenericDilation
