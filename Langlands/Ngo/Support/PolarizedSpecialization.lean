import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Basic

/-! # Splitting the specialized abelian Tate space -/

namespace Langlands.Ngo.Support

universe u v w x y

/-- Linear algebra of Ngô 7.7.5. The maps out of `P` are the projection to the
special abelian quotient and specialization followed by the generic projection.
Their pullbacks of the two forms agree. The generic action fixes the image of
specialization and preserves the generic form. -/
def PolarizedSpecializationStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : Type v) [Group G]
    (P : Type w) [AddCommGroup P] [Module F P]
    (A : Type x) [AddCommGroup A] [Module F A]
    (B : Type y) [AddCommGroup B] [Module F B] [Module.Finite F B]
    (q : P →ₗ[F] A) (s : P →ₗ[F] B) (a : LinearMap.BilinForm F A)
    (b : LinearMap.BilinForm F B) (ρ : Representation F G B),
    a.Nondegenerate → b.IsAlt →
    (∀ p p' : P, b (s p) (s p') = a (q p) (q p')) →
    (∀ (g : G) (x y : B), b (ρ g x) (ρ g y) = b x y) →
    (∀ (g : G) (p : P), ρ g (s p) = s p) →
    ∀ β : A →ₗ[F] P, q.comp β = LinearMap.id →
      let i := s.comp β
      let U := b.orthogonal (LinearMap.range i)
      Function.Injective i ∧ IsCompl (LinearMap.range i) U ∧
        ∀ (g : G) (x : B), x ∈ U → ρ g x ∈ U

end Langlands.Ngo.Support
