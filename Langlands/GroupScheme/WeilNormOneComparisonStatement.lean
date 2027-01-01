import Langlands.Algebra.CentralSimple.UnitaryPoints
import Langlands.GroupScheme.CentralSimpleNormOne
import Langlands.GroupScheme.AffineWeilRestriction
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.LocalGroupIso

/-! # Geometric comparison of Weil restrictions of norm-one groups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme
open CentralSimpleUnits CentralSimple GaloisCocycle

/-- The underlying tensor of a point of the Weil restriction of a norm-one group. -/
def weilNormOneTensor (k E A : Type u) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]
    (R : Type u) [CommRing R] [Algebra k R]
    (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶
      (AffineWeil.groupScheme k E (normOne E A)).X) : R ⊗[k] A :=
  (UnitaryPoints.tensorEquiv k E A R).symm
    (normOneAffinePointsEquiv E A (CommAlgCat.of E (E ⊗[k] R))
      (AffineWeil.pointsEquiv k E (normOne E A) R x)).val.val

/-- A comparison fixing the center induces a geometric isomorphism with inner
Galois discrepancies and the prescribed action on tensors over test algebras. -/
def WeilNormOneComparisonStatement : Prop :=
  ∀ {k E Ω A B : Type u} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]
    [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B],
    reducedDegree E A = reducedDegree E B →
    ∀ e : Ω ⊗[k] A ≃ₐ[Ω] Ω ⊗[k] B,
      (∀ a : E, e (1 ⊗ₜ[k] algebraMap E A a) = 1 ⊗ₜ[k] algebraMap E B a) →
      let G := AffineWeil.groupScheme k E (normOne E A)
      let H := AffineWeil.groupScheme k E (normOne E B)
      ∃ φ : LocalGroupIso G H (cover k Ω),
        (∀ σ : Ω ≃ₐ[k] Ω, ∃ g : cover k Ω ⟶ G.X,
          ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k Ω) (x : Z ⟶ G.X),
            φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow k Ω σ) x) ∧
        ∀ (R : Type u) [CommRing R] [Algebra k R] (f : Ω →ₐ[k] R),
          ∃ c : R ⊗[k] A ≃ₐ[R] R ⊗[k] B,
            (∀ x : A, c (1 ⊗ₜ[k] x) = Algebra.TensorProduct.map f (AlgHom.id k B) (e (1 ⊗ₜ[k] x))) ∧
            ∀ x, weilNormOneTensor k E B R
              (φ.toFun ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) x) =
              c (weilNormOneTensor k E A R x)

end Langlands.GroupScheme
