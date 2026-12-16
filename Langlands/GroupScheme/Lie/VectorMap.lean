import Langlands.GroupScheme.Lie.VectorScheme
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Differentials and scalar multiplication on affine Lie schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

/-- The tangent vector over the function algebra corresponding to its identity map. -/
def universalVector : Additive (lieKernel G (functionAlgebra G)) :=
  (evaluation G (functionAlgebra G)).symm (AlgHom.id R _)

/-- Scalar multiplication by a section of the base ring. -/
def vectorScale (c : R) : vectorScheme G ⟶ vectorScheme G :=
  vectorPoints G (functionAlgebra G) (algebraMap R (functionAlgebra G) c • universalVector G)

variable {G} {H : GroupScheme (Spec R)} [IsAffineHom H.X.hom]

/-- The differential on Lie schemes, obtained by applying the given group morphism
at the universal dual-number point. -/
def vectorMap (f : G ⟶ H) : vectorScheme G ⟶ vectorScheme H :=
  vectorPoints H (functionAlgebra G) (targetMapLinear f _ (universalVector G))

/-- The represented differential is functorial and commutes with scalar multiplication. -/
def VectorMapStatement : Prop :=
  ∀ {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom],
    vectorMap (𝟙 G) = 𝟙 (vectorScheme G) ∧
    vectorScale G 1 = 𝟙 (vectorScheme G) ∧
    (∀ a b : R, vectorScale G (a * b) = vectorScale G b ≫ vectorScale G a) ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A] (x : Additive (lieKernel G A)) (c : R),
      vectorPoints G A x ≫ vectorScale G c = vectorPoints G A (algebraMap R A c • x)) ∧
    ∀ (H : GroupScheme (Spec R)) [IsAffineHom H.X.hom] (f : G ⟶ H),
      (∀ (A : Type u) [CommRing A] [Algebra R A] (x : Additive (lieKernel G A)),
        vectorPoints G A x ≫ vectorMap f = vectorPoints H A (targetMapLinear f A x)) ∧
      (∀ c : R, vectorScale G c ≫ vectorMap f = vectorMap f ≫ vectorScale H c) ∧
      ∀ (K : GroupScheme (Spec R)) [IsAffineHom K.X.hom] (g : H ⟶ K),
        vectorMap (f ≫ g) = vectorMap f ≫ vectorMap g

end Langlands.GroupScheme.Lie
