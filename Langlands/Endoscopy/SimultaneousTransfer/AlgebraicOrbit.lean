import Langlands.Endoscopy.TwistedSpace
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.IdentityComponentRationalQuotient
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.LocalField.ResidueNormalization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Identify the twisted space with a chart at a rational base point. -/
def rationalTwist (θ : G ≅ G) : TwistedSpace (rationalPoints G) (rationalPoints G) :=
  TwistedSpace.ofAut (rationalPoints.mapEquiv θ)

/-- The action of `p θ` by conjugation on the algebraic group. -/
def adjointAt (θ : G ≅ G) (p : rationalPoints G) : G ≅ G := θ ≪≫ G.innerIso p

/-- The image of the rational points of the neutral component. -/
def neutralPoints {Z : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (i : Z ⟶ G) : Subgroup (rationalPoints G) :=
  (rationalPoints.map (identityComponentι Z ≫ i)).range

/-- The rational component count for a represented twisted centralizer. -/
def SchemeCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (θ : G ≅ G) (p : rationalPoints G) (Z : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (i : Z ⟶ G),
    (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i →
      let C := (rationalTwist θ).centralizer p
      (rationalPoints.map i).range = C ∧ neutralPoints i ≤ C ∧
        Nonempty (LeftQuotient ((neutralPoints i).subgroupOf C) ≃
          IdentityComponent.RationalComponentQuotient Z)

/-- The linear action on the Lie algebra in the rational chart. -/
def adjointDifferential [IsAffineHom G.X.hom] (θ : G ≅ G) (p : rationalPoints G) :
    Module.End F (Additive (lieKernel G F)) := Lie.targetMapLinear (adjointAt θ p).hom F

/-- The image of the Lie algebra of the neutral component. -/
def neutralTangent [IsAffineHom G.X.hom] {Z : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (i : Z ⟶ G) :
    Submodule F (Additive (lieKernel G F)) :=
  letI : CommGroup (lieKernel (identityComponent Z) F) := lieKernelCommGroup (identityComponent Z)
  letI : Module F (Additive (lieKernel (identityComponent Z) F)) :=
    lieKernelModule (identityComponent Z)
  LinearMap.range (Lie.targetMapLinear (identityComponentι Z ≫ i) F)

/-- The fixed tangent space at the identity is exactly the Lie algebra
of the connected twisted centralizer inside the ambient Lie algebra. -/
def FixedTangentStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (θ : G ≅ G) (p : rationalPoints G)
    (Z : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (i : Z ⟶ G),
    (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i →
      LinearMap.ker (LinearMap.id - adjointDifferential θ p) = neutralTangent i

/-- The determinant on the quotient by the fixed subspace. -/
def movingDet {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a : V →ₗ[F] V) : F :=
  let b := LinearMap.id - a
  let K := LinearMap.ker b
  LinearMap.det (K.mapQ K b (by
    intro x hx
    change b x ∈ K
    rw [LinearMap.mem_ker.mp hx]
    exact K.zero_mem))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Nonnegative square-root convention for both the orbital and twist factors. -/
def sqrtMovingDet {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a : V →ₗ[F] V) : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (movingDet a))

/-- The normalization at a semisimple point, using the actual differential. -/
def sqrtDiscriminant [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (p : rationalPoints G) : ℂ :=
  sqrtMovingDet (adjointDifferential θ p)

end Langlands.Endoscopy.SimultaneousTransfer
