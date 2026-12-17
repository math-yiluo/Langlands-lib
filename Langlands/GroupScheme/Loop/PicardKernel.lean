import Langlands.GroupScheme.Loop.GenericComparison
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Mathlib.RingTheory.Length
import Mathlib.Topology.KrullDimension

/-! # The affine kernel for a change of smooth integral model -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}}
  (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [Smooth J.X.hom]

/-- A commutative group law on framed classes, natural on coefficient algebras
and inducing multiplication of loop classes on framed trivial torsors. -/
structure PicardLaw where
  group (A : CommAlgCat.{u} k) : CommGroup (Grassmannian J A)
  natural {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x y : Grassmannian J A) :
    letI := group A
    letI := group B
    mapGrassmannian J f (x * y) = mapGrassmannian J f x * mapGrassmannian J f y
  loop_mul (A : CommAlgCat.{u} k) (x y : (loop J).obj A) :
    letI := group A
    (Quotient.mk _ (ofLoop J (x * y)) : Grassmannian J A) =
      Quotient.mk _ (ofLoop J x) * Quotient.mk _ (ofLoop J y)

variable {J} {H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} [Smooth H.X.hom]

/-- Representation on all affine tests, including the group law. -/
structure KernelPresentation (L : PicardLaw J) (p : grassmannian J ⟶ grassmannian H)
    (Q : GroupScheme (Spec k)) where
  incl (A : CommAlgCat.{u} k) : letI := L.group A
                              Q.affinePointFunctor.obj A →* Grassmannian J A
  natural {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Q.affinePointFunctor.obj A) :
    mapGrassmannian J f (incl A x) = incl B (Q.affinePointFunctor.map f x)
  injective (A : CommAlgCat.{u} k) : Function.Injective (incl A)
  range (A : CommAlgCat.{u} k) (x : Grassmannian J A) :
    x ∈ Set.range (incl A) ↔ p.app A x = Quotient.mk _ (ofLoop H (1 : (loop H).obj A))

/-- Colength of the homomorphism of integral Lie modules. -/
def lieColength {R : CommRingCat.{u}} {G G' : GroupScheme (Spec R)}
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] (f : G ⟶ G') : ℕ∞ :=
  Module.length R (Additive (lieKernel G' R) ⧸ LinearMap.range (Lie.targetMapLinear f R))

/-- The kernel of the map of local Picard groups is affine of finite type,
with dimension equal to the colength of the map of Lie algebras. -/
def PicardKernelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (G G' : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsCommMonObj G.X] [IsCommMonObj G'.X]
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [Smooth G.X.hom] [Smooth G'.X.hom]
    (f : G ⟶ G'), IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f) →
    ∀ (L : PicardLaw (k := CommRingCat.of K) G)
      (p : grassmannian (k := CommRingCat.of K) G ⟶ grassmannian (k := CommRingCat.of K) G'),
      IsLoopMap f p →
      ∃ Q : GroupScheme (Spec (CommRingCat.of K)),
        IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
        Nonempty (KernelPresentation L p Q) ∧
        topologicalKrullDim Q.X.left = (↑(lieColength f) : WithBot ℕ∞)

end Langlands.GroupScheme.Loop
