import Langlands.AbelianScheme.GeometricChevalley
import Langlands.AbelianScheme.Tate.PrimeAdic
import Mathlib.NumberTheory.Padics.Complex

/-! # The Chevalley sequence with algebraic closure coefficients -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.CommGroupScheme

/-- The rational Tate space of the group of `k`-points, with scalars
extended from `ℚ_[ℓ]` to its algebraic closure. -/
abbrev TateSpace {k : Type u} [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    (ℓ : ℕ) [Fact ℓ.Prime] :=
  PadicAlgCl ℓ ⊗[ℚ_[ℓ]] GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ

/-- The linear map on Tate spaces induced by a homomorphism. -/
def tateSpaceMap {k : Type u} [Field k] {G H : CommGroupScheme (Spec (CommRingCat.of k))}
    (ℓ : ℕ) [Fact ℓ.Prime] (f : G ⟶ H) :
    G.TateSpace ℓ →ₗ[PadicAlgCl ℓ] H.TateSpace ℓ :=
  (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (groupHom f)).baseChange
    (PadicAlgCl ℓ)

end Langlands.CommGroupScheme

namespace Langlands.AbelianScheme

open CommGroupScheme

/-- Short exactness of the geometric Chevalley sequence, existence of
a linear section and the dimensions entering the amplitude calculation. -/
def GeometricChevalleyTateStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k))) (d : ℕ),
      SmoothOfRelativeDimension d G.X.hom → ConnectedSpace G.X.left →
    ∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (a : ℕ), A.HasRelativeDimension a →
    ∀ (q : G ⟶ A.toCommGroupScheme), IsGeometricChevalleyQuotient G A q →
      Function.Injective (tateSpaceMap ℓ (CommGroupScheme.kernelι q)) ∧
      Function.Exact (tateSpaceMap ℓ (CommGroupScheme.kernelι q)) (tateSpaceMap ℓ q) ∧
      Function.Surjective (tateSpaceMap ℓ q) ∧
      (∃ β : A.toCommGroupScheme.TateSpace ℓ →ₗ[PadicAlgCl ℓ] G.TateSpace ℓ,
        (tateSpaceMap ℓ q).comp β = LinearMap.id) ∧
      FiniteDimensional (PadicAlgCl ℓ) ((CommGroupScheme.kernel q).TateSpace ℓ) ∧
      FiniteDimensional (PadicAlgCl ℓ) (G.TateSpace ℓ) ∧
      FiniteDimensional (PadicAlgCl ℓ) (A.toCommGroupScheme.TateSpace ℓ) ∧
      Module.finrank (PadicAlgCl ℓ) (G.TateSpace ℓ) ≤ d + a ∧
      Module.finrank (PadicAlgCl ℓ) (A.toCommGroupScheme.TateSpace ℓ) = 2 * a

end Langlands.AbelianScheme
