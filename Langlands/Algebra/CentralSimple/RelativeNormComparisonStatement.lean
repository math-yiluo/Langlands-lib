import Langlands.Algebra.CentralSimple.UnitaryPoints

/-! # Comparing central simple algebras after restriction of scalars -/

universe u
open scoped TensorProduct

namespace Langlands.CentralSimple
open UnitaryPoints

/-- Over a geometric point, two central simple algebras of the same degree over a
finite separable extension admit a center-preserving comparison. Such comparisons
are unique up to norm-one conjugation and preserve the relative norm on test rings. -/
def RelativeNormComparisonStatement : Prop :=
  ∀ {k E Ω A B : Type u} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]
    [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B],
    reducedDegree E A = reducedDegree E B →
    let P := fun e : Ω ⊗[k] A ≃ₐ[Ω] Ω ⊗[k] B =>
      ∀ a : E, e (1 ⊗ₜ[k] algebraMap E A a) = 1 ⊗ₜ[k] algebraMap E B a
    (∃ e, P e) ∧ ∀ e, P e →
      (∀ d, P d → ∃ g : (Ω ⊗[k] A)ˣ, relativeNorm k E A Ω g = 1 ∧
        ∀ x, d x = e (↑g * x * ↑g⁻¹)) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (f : Ω →ₐ[k] R)
        (c : R ⊗[k] A →ₐ[R] R ⊗[k] B),
        (∀ x : A, c (1 ⊗ₜ[k] x) = Algebra.TensorProduct.map f (AlgHom.id k B) (e (1 ⊗ₜ[k] x))) →
        ∀ x : (R ⊗[k] A)ˣ, relativeNorm k E B R (Units.map c.toMonoidHom x) =
          relativeNorm k E A R x

end Langlands.CentralSimple
