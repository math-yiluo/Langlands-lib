import Langlands.Ngo.ToralQuotient
import Langlands.GroupScheme.Lie.CocharacterTangent

/-! # Character differentials and the split toral algebra -/

open AlgebraicGeometry
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {A : Type u} [CommRing A] [Algebra k A]

/-- A toral coordinate point represents a tangent vector if its values on
characters are the coefficients of ε in their dual-number evaluations. -/
def IsToralTangent (ξ : lieKernel T.toGrp A)
    (x : toralAlgebra k (characterLattice T) →ₐ[k] A) : Prop :=
  ∀ χ : characterLattice T,
    x (toralLinear k χ) = (Lie.characterValue χ ξ.val : DualNumber A).snd

theorem IsToralTangent.unique {ξ : lieKernel T.toGrp A}
    {x y : toralAlgebra k (characterLattice T) →ₐ[k] A}
    (hx : IsToralTangent ξ x) (hy : IsToralTangent ξ y) : x = y :=
  toralAlgHom_ext k fun χ => (hx χ).trans (hy χ).symm

/-- The coordinates of a cocharacter tangent are the integral pairings. -/
theorem IsToralTangent.cocharacter {y : cocharacterLattice T}
    {x : toralAlgebra k (characterLattice T) →ₐ[k] k}
    (hx : IsToralTangent (Lie.cocharacterTangent y) x) (χ : characterLattice T) :
    x (toralLinear k χ) = (latticePairing T χ y : k) :=
  (hx χ).trans (Lie.characterValue_cocharacterTangent_snd χ y)

end

/-- Over every test algebra, the character differentials give a bijection
for a split torus, natural under coefficient change. -/
def ToralTangentStatement : Prop :=
  ∀ (k : Type u) [Field k] (T : CommGroupScheme (Spec (CommRingCat.of k))),
    IsSplitTorus T.toGrp →
      ∃ e : ∀ (A : Type u) [CommRing A] [Algebra k A],
        lieKernel T.toGrp A ≃ (toralAlgebra k (characterLattice T) →ₐ[k] A),
        (∀ (A : Type u) [CommRing A] [Algebra k A] (ξ : lieKernel T.toGrp A),
          IsToralTangent ξ (e A ξ)) ∧
        (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
          (f : A →ₐ[k] B) (ξ : lieKernel T.toGrp A),
          e B (lieKernelMap T.toGrp f ξ) = f.comp (e A ξ))

end Langlands.Ngo
