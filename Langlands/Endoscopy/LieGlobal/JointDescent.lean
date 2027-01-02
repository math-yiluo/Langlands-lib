import Langlands.GroupScheme.Lie.Adjoint

/-! # Simultaneous descent of a Lie vector and a group element -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

/-- The adjoint stabilizer of `X` and the centralizer of `t` agree on
points over the indicated coefficient ring. -/
def SameStabilizer {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {B : Type u} [CommRing B] [Algebra k B]
    (X : Additive (lieKernel G B)) (t : Lie.AffinePoints G B) : Prop :=
  ∀ g : Lie.AffinePoints G B, adjoint G B g X = X ↔ g * t * g⁻¹ = t

/-- If the pair is stable under coefficient change up to simultaneous
conjugation, its conjugates descend together to the fixed ring. -/
def JointDescentStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {B : Type u} [CommRing B] [Algebra k B]
    (X : Additive (lieKernel G B)) (t : Lie.AffinePoints G B),
    SameStabilizer X t →
    (∀ g h : Lie.AffinePoints G B,
      adjoint G B g X = adjoint G B h X ↔ g * t * g⁻¹ = h * t * h⁻¹) ∧
    ∀ {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] B), Function.Injective f →
    ∀ {I : Type u} (σ : I → B →ₐ[k] B),
      (∀ b : B, b ∈ Set.range f ↔ ∀ i, σ i b = b) →
      (∀ i, ∃ h : Lie.AffinePoints G B,
        lieKernelMapLinear G (σ i) X = adjoint G B h X ∧
        Lie.affineMap G (σ i) t = h * t * h⁻¹) →
      ∀ g : Lie.AffinePoints G B,
        adjoint G B g X ∈ Set.range (lieKernelMapLinear G f) ↔
          g * t * g⁻¹ ∈ Set.range (Lie.affineMap G f)

end Langlands.Endoscopy.LieGlobal
